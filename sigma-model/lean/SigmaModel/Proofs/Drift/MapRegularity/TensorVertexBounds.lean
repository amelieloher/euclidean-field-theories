module

public import SigmaModel.Proofs.Drift.MapRegularity.VertexBounds

/-!
# Uniform action vertex estimates, L2343–2348

Each coefficient pays for the star through its positions. The
constants depend only on the offsets, weights and input norm ball.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace SigmaModel.DriftMapRegularity

noncomputable section

def actionRoot {J : Type} {d m k : ℕ} (hm : 0 < m) (s : ActionChoice J d m k) :
    Fin (actionVertex s).sites :=
  ⟨0, by
    rcases s with b | b | b
    · exact hm
    · exact Nat.zero_lt_one
    · exact Nat.zero_lt_one⟩

theorem action_sites_le {J : Type} {d m k : ℕ} (hm : 0 < m) (s : ActionChoice J d m k) :
    (actionVertex s).sites ≤ m := by
  rcases s with b | b | b
  · exact le_rfl
  · exact hm
  · exact hm

def actionBudget {g : StepGrid} {d m k : ℕ} (hm : 0 < m) (a B p q : ℝ)
    (s : ActionChoice g.block d m k) : ℝ :=
  match s with
  | .inl b => 4 * (max 1 B) * |p| *
      Real.exp (a / g.side * ∑ i, euclNorm ((b i).1.val - (b ⟨0, hm⟩).1.val))
  | .inr (.inl b) => |blockChartJet (fun k : g.block => g.weight k.val) m
        (fun i => blockBasis (b i))|
  | .inr (.inr _) => |q|

theorem actionBudget_nonneg {g : StepGrid} {d m k : ℕ} (hm : 0 < m)
    (a B p q : ℝ) (s : ActionChoice g.block d m k) :
    0 ≤ actionBudget hm a B p q s := by
  rcases s with b | b | b <;> simp only [actionBudget] <;> positivity

theorem action_coeff_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    {d m k : ℕ} (hm : 0 < m) (T T' : DriftTensor d X m) {a h B δ : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hscale : a * (m : ℝ) ≤ h * g.side)
    (hT : driftTensorNorm P.dist h T ≤ ENNReal.ofReal B)
    (hT' : driftTensorNorm P.dist h T' ≤ ENNReal.ofReal B)
    (hD : driftTensorNorm P.dist h (T' - T) ≤ ENNReal.ofReal δ)
    (p q u : ℝ) (hu : u ∈ Set.Icc (-1) 2) (j : ℕ) (s : ActionChoice g.block d m k)
    (z : Fin (actionVertex s).sites → Y) :
    |iteratedDeriv j (fun t => actionVertexCoeff (fun k : g.block => g.weight k.val)
      (ObsEnergy.blockSiteEquiv hg hPQ) (fun I w => affineLine (T I w) (T' I w) t) p q s z) u| ≤
      actionBudget hm a B p q s *
        Real.exp (-a * ∑ i, Q.dist (z (actionRoot hm s)) (z i)) * δ ^ j := by
  classical
  obtain ⟨_, _, hd⟩ := TorusSiteDist.proof
  rcases s with b | b | b
  · let I := fun i => ObsEnergy.blockSiteEquiv hg hPQ (z i, (b i).1)
    let w : Fin m → Amb d := fun i => EuclideanSpace.single (b i).2 1
    have hw (i : Fin m) : ‖w i‖ ≤ 1 := by simp [w]
    let D := ⨆ i : Fin m, ⨆ l : Fin m, P.dist (I i) (I l)
    let W := Real.exp (-h * D)
    let U := max 1 B
    have hU : 0 ≤ U := zero_le_one.trans (le_max_left _ _)
    have hw₀ : 0 ≤ W := Real.exp_nonneg _
    have h₁ := (entry_abs_le hB hT I w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 B) hw₀)
    have h₂ := (entry_abs_le hB hT' I w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 B) hw₀)
    have h₃ : |T' I w - T I w| ≤ U * W * δ := by
      refine (entry_abs_le hδ hD I w hw).trans ?_
      calc
        δ * W ≤ δ * (U * W) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw₀ (le_max_left _ _)) hδ
        _ = U * W * δ := by ring
    have he := affine_line_exp_bound hu hδ hw₀ hU h₁ h₂ h₃ j
    change |iteratedDeriv j (fun t => p * affineLine (T I w) (T' I w) t) u| ≤ _
    rw [show (fun t => p * affineLine (T I w) (T' I w) t) =
      (fun t => p • affineLine (T I w) (T' I w) t) from rfl,
      iteratedDeriv_fun_const_smul_field, smul_eq_mul, abs_mul]
    have hs := star_fine_comparison hg P Q hPQ (⟨0, hm⟩ : Fin m) z (fun i => (b i).1)
      ha hh hscale
    change W ≤ _ at hs
    refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
    change _ ≤ (4 * U * |p| *
      Real.exp (a / g.side * ∑ i, euclNorm ((b i).1.val - (b ⟨0, hm⟩).1.val))) *
      Real.exp (-a * ∑ i : Fin m, Q.dist (z ⟨0, hm⟩) (z i)) * δ ^ j
    have hcoef := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hU) (abs_nonneg p)
    calc
      _ = (4 * U * |p|) * W * δ ^ j := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hcoef)
        (pow_nonneg hδ _)).trans_eq (by dsimp only [U]; ac_rfl)
  · change Fin 1 → Y at z
    change |iteratedDeriv j (fun _ : ℝ => blockChartJet _ m (fun i => blockBasis (b i))) u| ≤ _
    change _ ≤ _ * Real.exp (-a * ∑ i : Fin 1, Q.dist (z 0) (z i)) * δ ^ j
    rw [Fin.sum_univ_one, (hd Y Q).self, mul_zero, Real.exp_zero, mul_one]
    cases j with
    | zero => simp [actionBudget]
    | succ j => simp [actionBudget, iteratedDeriv_const]; positivity
  · change Fin 1 → Y at z
    change |iteratedDeriv j (fun _ : ℝ => q) u| ≤ _
    change _ ≤ _ * Real.exp (-a * ∑ i : Fin 1, Q.dist (z 0) (z i)) * δ ^ j
    rw [Fin.sum_univ_one, (hd Y Q).self, mul_zero, Real.exp_zero, mul_one]
    cases j with
    | zero => simp [actionBudget]
    | succ j => simp [actionBudget, iteratedDeriv_const]; positivity

end

end SigmaModel.DriftMapRegularity




