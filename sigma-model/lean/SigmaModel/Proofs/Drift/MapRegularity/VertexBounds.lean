module

public import SigmaModel.Proofs.Drift.MapRegularity.ScalarKernels
public import SigmaModel.Proofs.Drift.MapRegularity.ActionVertices
public import SigmaModel.Proofs.Drift.MapRegularity.WickGraphWeight

/-!
# Vertex line bounds for `DriftMapRegularity`

L2343–2348. The input tensor's diameter decay controls the star
joining its position slots. The local observation and area
vertices have zero star length.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace SigmaModel.DriftMapRegularity

noncomputable section

def affineLine (x y u : ℝ) : ℝ := (1 - u) * x + u * y

theorem affine_line_smooth (x y u : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (affineLine x y) u :=
  (contDiffAt_const.sub contDiffAt_id).mul contDiffAt_const |>.add
    (contDiffAt_id.mul contDiffAt_const)

theorem affine_line_jet (x y u : ℝ) (j : ℕ) :
    iteratedDeriv j (affineLine x y) u =
      if j = 0 then affineLine x y u else if j = 1 then y - x else 0 := by
  have hd (t : ℝ) : HasDerivAt (affineLine x y) (y - x) t := by
    convert (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).mul_const x).add
      ((hasDerivAt_id t).mul_const y) using 1
    · funext v
      change (1 - v) * x + v * y = _
      simp [Pi.add_apply]
    · ring
  have he : deriv (affineLine x y) = fun _ => y - x := funext fun t => (hd t).deriv
  rcases j with _ | _ | j
  · simp
  · rw [iteratedDeriv_succ, iteratedDeriv_zero, he]
    simp
  · rw [iteratedDeriv_succ', he]
    simp [iteratedDeriv_const]

theorem affine_line_exp_bound {x y u δ W B : ℝ} (hu : u ∈ Set.Icc (-1) 2)
    (hδ : 0 ≤ δ) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hx : |x| ≤ B * W) (hy : |y| ≤ B * W) (hd : |y - x| ≤ B * W * δ) (j : ℕ) :
    |iteratedDeriv j (affineLine x y) u| ≤ (4 * B) * W * δ ^ j := by
  rw [affine_line_jet]
  rcases j with _ | _ | j
  · simp only [pow_zero, mul_one]
    have h₁ : |1 - u| ≤ 2 := abs_le.mpr (by constructor <;> linarith [hu.1, hu.2])
    have h₂ : |u| ≤ 2 := abs_le.mpr (by constructor <;> linarith [hu.1, hu.2])
    unfold affineLine
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₃ := mul_le_mul h₁ hx (abs_nonneg _) (by norm_num)
    have h₄ := mul_le_mul h₂ hy (abs_nonneg _) (by norm_num)
    linarith only [h₃, h₄]
  · simp only [Nat.zero_add, pow_one]
    exact hd.trans (by nlinarith [mul_nonneg (mul_nonneg hB hW) hδ])
  · have hp : 0 ≤ (4 * B) * W * δ ^ (j + 2) := by positivity
    simpa using hp

theorem star_fine_comparison {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {g : StepGrid}
    (hg : g.IsLawful) (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    {m : ℕ} (i₀ : Fin m) (z : Fin m → Y) (b : Fin m → g.block) {h a : ℝ}
    (ha : 0 ≤ a) (_hh : 0 ≤ h)
    (hscale : a * (m : ℝ) ≤ h * g.side) :
    let S := ∑ i, Q.dist (z i₀) (z i)
    let I := fun i => ObsEnergy.blockSiteEquiv hg hPQ (z i, b i)
    let D := ⨆ i : Fin m, ⨆ j : Fin m, P.dist (I i) (I j)
    let R := ∑ i, euclNorm ((b i).val - (b i₀).val)
    Real.exp (-h * D) ≤ Real.exp (a / g.side * R) * Real.exp (-a * S) := by
  intro S I D R
  have hL : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hD (i j : Fin m) : P.dist (I i) (I j) ≤ D :=
    (le_ciSup (Set.finite_range (fun k : Fin m => P.dist (I i) (I k))).bddAbove j).trans
      (le_ciSup (Set.finite_range (fun l : Fin m => ⨆ k : Fin m, P.dist (I l) (I k))).bddAbove i)
  classical
  obtain ⟨_, _, hm⟩ := TorusSiteDist.proof
  have hD₀ : 0 ≤ D := ((hm X P).nonneg _ _).trans (hD i₀ i₀)
  have h₁ : (g.side : ℝ) * S ≤ (m : ℝ) * D + R := by
    dsimp only [S, R]
    have hconst : (m : ℝ) * D = ∑ _ : Fin m, D := by simp
    rw [mul_sum, hconst, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    refine (block_distance_le hg P Q hPQ (z i₀) (z i) (b i₀) (b i)).trans ?_
    simpa only [I, ObsEnergy.blockSiteEquiv_apply] using add_le_add_left (hD i₀ i) _
  have h₂ : a / g.side * (m : ℝ) ≤ h := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hL]
    exact hscale
  have h₃ := mul_le_mul_of_nonneg_left h₁ (div_nonneg ha hL.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hL.ne', mul_add, ← mul_assoc] at h₃
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [h₃, mul_le_mul_of_nonneg_right h₂ hD₀]

theorem action_coeff_affine {J X Y : Type} [Fintype J] [DecidableEq J] {d m k : ℕ}
    (ω : J → ℝ) (site : Y × J → X) (T T' : DriftTensor d X m) (p q : ℝ)
    (s : ActionChoice J d m k) (z : Fin (actionVertex s).sites → Y) (u : ℝ) :
    actionVertexCoeff ω site (fun I w => affineLine (T I w) (T' I w) u) p q s z =
      affineLine (actionVertexCoeff ω site T p q s z)
        (actionVertexCoeff ω site T' p q s z) u := by
  rcases s with b | b | b <;> simp only [actionVertexCoeff, affineLine] <;> ring

end

end SigmaModel.DriftMapRegularity


