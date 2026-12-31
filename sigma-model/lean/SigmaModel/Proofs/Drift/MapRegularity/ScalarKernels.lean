module

public import SigmaModel.Proofs.Drift.MapRegularity.KernelBounds
public import SigmaModel.Proofs.Drift.MapRegularity.BlockMetric
public import SigmaModel.Statements.Drift.MapRegularity
public import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Drift.MapRegularity.CovarianceFold

/-!
# Scalar line estimates for `DriftMapRegularity`

L2310–2327 and L2346–2348. The finite inverse and the prediction
rows are differentiated using the affine precision and its resolvent.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.Operator

namespace SigmaModel.DriftMapRegularity

noncomputable section

def precisionLine {X Y : Type} [Fintype X] [Fintype Y] (Q : Matrix Y X ℝ)
    (K K' : Matrix X X ℝ) (u : ℝ) : Matrix X X ℝ :=
  (K + Qᵀ * Q) + u • (K' - K)

theorem precisionLine_mix {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (T T' : DriftTensors d X) (u : ℝ) :
    precisionLine Q (Matrix.of T.K) (Matrix.of T'.K) u =
      Matrix.of (T.mix T' u).K + Qᵀ * Q := by
  ext x y
  change (T.K x y + (Qᵀ * Q) x y) + u * (T'.K x y - T.K x y) =
    ((1 - u) * T.K x y + u * T'.K x y) + (Qᵀ * Q) x y
  ring

theorem inverse_jet_quotient {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    (P : Periods X) {a b R M δ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (A B : Matrix X X ℝ) (u : ℝ) (hA : IsUnit (A + u • B))
    (hC : ∀ x y, |((A + u • B)⁻¹ : Matrix X X ℝ) x y| ≤ R * Real.exp (-b * P.dist x y))
    (hB : ∀ x y, |B x y| ≤ (M * δ) * Real.exp (-b * P.dist x y))
    (n j : ℕ) (hj : j ≤ n) (x y : X) :
    let E := latticeExpSum (b - a)
    let U := max 1 (R * E)
    let V := max 1 (M * E)
    |iteratedDeriv j (fun v : ℝ => ((A + v • B)⁻¹ : Matrix X X ℝ) x y) u| ≤
      ((n.factorial : ℝ) * U ^ (n + 1) * V ^ n) *
        Real.exp (-a * P.dist x y) * δ ^ j := by
  intro E U V
  obtain ⟨_, _, ht⟩ := TorusSiteDist.proof
  have hd := ht X P
  have hE := latticeExpSum_nonneg (b - a)
  have hC' := quotient_kernel_bound P hab hR hC
  have hB' := quotient_kernel_bound P hab (mul_nonneg hM hδ) hB
  have H := inverse_entry_bound ha hd.nonneg hd.triangle A B u hA
    (mul_nonneg hR hE) (mul_nonneg (mul_nonneg hM hδ) hE) hC' hB' j x y
  change _ ≤ (j.factorial : ℝ) * (R * E) ^ (j + 1) * (M * δ * E) ^ j at H
  rw [show M * δ * E = (M * E) * δ by ring, mul_pow (M * E) δ j, ← mul_assoc] at H
  have hcoef : (j.factorial : ℝ) * (R * E) ^ (j + 1) * (M * E) ^ j ≤
      (n.factorial : ℝ) * U ^ (n + 1) * V ^ n := by
    have hU : 1 ≤ U := le_max_left _ _
    have hV : 1 ≤ V := le_max_left _ _
    have hjf : (j.factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.factorial_le hj
    exact mul_le_mul
      (mul_le_mul hjf
        ((pow_le_pow_left₀ (mul_nonneg hR hE) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ hU (Nat.succ_le_succ hj)))
        (pow_nonneg (mul_nonneg hR hE) _) (Nat.cast_nonneg _))
      ((pow_le_pow_left₀ (mul_nonneg hM hE) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ hV hj))
      (pow_nonneg (mul_nonneg hM hE) _) (by positivity)
  have hw := H.trans (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hδ _))
  have hf := (le_div_iff₀ (Real.exp_pos (a * P.dist x y))).mpr
    ((mul_comm _ _).trans_le hw)
  rw [neg_mul, Real.exp_neg]
  convert hf using 1
  ring

theorem fine_bound_to_coarse {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (x y : Y) (k l : g.block) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a * P.dist (ObsEnergy.blockSiteEquiv hg hPQ (x, k))
      (ObsEnergy.blockSiteEquiv hg hPQ (y, l))) ≤
      Real.exp (a * euclNorm (l.val - k.val)) *
        Real.exp (-(a * g.side) * Q.dist x y) := by
  simp only [ObsEnergy.blockSiteEquiv_apply]
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (block_distance_le hg P Q hPQ x y k l) ha
  linarith only [h, mul_add a (P.dist (P.siteOf g Q x k) (P.siteOf g Q y l))
    (euclNorm (l.val - k.val)), mul_assoc a (g.side : ℝ) (Q.dist x y)]

theorem average_block_entry {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] {g : StepGrid}
    (hg : g.IsLawful) (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (z : Y) (k : g.block) :
    driftAverageMatrix g P Q z (ObsEnergy.blockSiteEquiv hg hPQ (z, k)) = g.weight k := by
  classical
  unfold driftAverageMatrix
  rw [Finset.sum_eq_single k.val]
  · simp [ObsEnergy.blockSiteEquiv_apply]
  · intro l hl h
    have hne : P.siteOf g Q z l ≠ ObsEnergy.blockSiteEquiv hg hPQ (z, k) := by
      rw [← ObsEnergy.blockSiteEquiv_apply hg hPQ (z, ⟨l, hl⟩)]
      exact fun he => h
        (congrArg (Subtype.val ∘ Prod.snd) ((ObsEnergy.blockSiteEquiv hg hPQ).injective he))
    exact ite_eq_right hne
  · exact fun hk => (hk k.property).elim

theorem driftAverageMatrix_block_sum {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] {g : StepGrid}
    (hg : g.IsLawful) (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q) (z : Y) (x : X) :
    driftAverageMatrix g P Q z x =
      ∑ k : g.block, if ObsEnergy.blockSiteEquiv hg hPQ (z, k) = x then g.weight k else 0 := by
  rw [driftAverageMatrix, ← Finset.sum_coe_sort]
  simp only [ObsEnergy.blockSiteEquiv_apply]

theorem prediction_block_sum {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] {g : StepGrid}
    (hg : g.IsLawful) (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (C : Matrix X X ℝ) (x : X) (y : Y) :
    (C * (driftAverageMatrix g P Q)ᵀ) x y =
      ∑ k : g.block, g.weight k * C x (ObsEnergy.blockSiteEquiv hg hPQ (y, k)) := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, driftAverageMatrix_block_sum hg P Q hPQ,
    mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single (ObsEnergy.blockSiteEquiv hg hPQ (y, k))]
  · simp only [ite_true, mul_comm]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem prediction_line_smooth {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] {g : StepGrid}
    (hg : g.IsLawful) (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (C : ℝ → Matrix X X ℝ) (u : ℝ) (n : ℕ)
    (hs : ∀ x y, ContDiffAt ℝ n (fun t => C t x y) u) (x : X) (y : Y) :
    ContDiffAt ℝ n (fun t => (C t * (driftAverageMatrix g P Q)ᵀ) x y) u := by
  simp_rw [prediction_block_sum hg P Q hPQ]
  exact ContDiffAt.sum fun k _ => contDiffAt_const.mul (hs _ _)

theorem prediction_jet_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (C : ℝ → Matrix X X ℝ) (u a δ : ℝ) (j : ℕ) (_hδ : 0 ≤ δ)
    (hs : ∀ x y, ContDiffAt ℝ j (fun t => C t x y) u)
    (B : g.block → g.block → ℝ) (_hB : ∀ k l, 0 ≤ B k l)
    (hb : ∀ x y k l, |iteratedDeriv j (fun t => C t
      (ObsEnergy.blockSiteEquiv hg.lawful hPQ (x, k))
      (ObsEnergy.blockSiteEquiv hg.lawful hPQ (y, l))) u| ≤
        B k l * Real.exp (-a * Q.dist x y) * δ ^ j)
    (x y : Y) (k : g.block) :
    |iteratedDeriv j (fun t => (C t * (driftAverageMatrix g P Q)ᵀ)
      (ObsEnergy.blockSiteEquiv hg.lawful hPQ (x, k)) y) u| ≤
      (∑ l : g.block, g.weight l * B k l) * Real.exp (-a * Q.dist x y) * δ ^ j := by
  let X₀ := ObsEnergy.blockSiteEquiv hg.lawful hPQ (x, k)
  simp_rw [prediction_block_sum hg.lawful P Q hPQ]
  rw [iteratedDeriv_fun_sum fun l _ => contDiffAt_const.mul (hs X₀ _)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [show ∀ l : g.block,
        (fun t => g.weight l * C t X₀ (ObsEnergy.blockSiteEquiv hg.lawful hPQ (y, l))) =
          (fun t => g.weight l • C t X₀ (ObsEnergy.blockSiteEquiv hg.lawful hPQ (y, l))) from
            fun _ => rfl, iteratedDeriv_fun_const_smul_field, smul_eq_mul, abs_mul,
          abs_of_nonneg (ObsEnergy.grid_weight_nonneg hg _)]
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun l _ => (mul_le_mul_of_nonneg_left (hb x y k l)
    (ObsEnergy.grid_weight_nonneg hg _)).trans_eq ?_
  ring

end

end SigmaModel.DriftMapRegularity


