module

public import SigmaModel.Statements.Del.RefinementPieces
import SigmaModel.Proofs.Del.RefinementEstimates.SummableRecurrence
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# DelRefinementEstimates: bounds for the change radii
The summable growth bound of P2:L4408–4412.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Del

private theorem radius_nonneg (L b : ℕ) (η : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ j, 0 ≤ refineRadius L η C b j := by
  intro j
  induction j with
  | zero => exact Nat.cast_nonneg b
  | succ j ih =>
    rw [refineRadius]
    exact add_nonneg ih (mul_nonneg (mul_nonneg hC (by positivity))
      (by have := Real.log_nonneg (show 1 ≤ 2 + refineRadius L η C b j by linarith)
          positivity))

private theorem radius_step (L b j : ℕ) (η : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    refineRadius L η C b (j+1)+1 ≤
      (1+C*((L : ℝ)⁻¹)^j*((j : ℝ)+4+|Real.log η|))*(refineRadius L η C b j+1) := by
  let l := refineRadius L η C b j
  have hl : 0 ≤ l := radius_nonneg L b η hC j
  have hlog : Real.log (2+l) ≤ 1+l := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2+l by linarith)]
  rw [refineRadius, zpow_neg, zpow_natCast, ← inv_pow, Nat.cast_succ]
  change l + C*((L : ℝ)⁻¹)^j*(1+((j : ℝ)+1)+|Real.log η|+Real.log (2+l))+1 ≤ _
  have ha : 0 ≤ C*((L : ℝ)⁻¹)^j := by positivity
  have hb : 0 ≤ (j : ℝ)+3+|Real.log η| := by positivity
  have hc := mul_nonneg ha hl
  nlinarith [mul_nonneg hc hb, mul_le_mul_of_nonneg_left hlog ha]

/-- The change-radius recursion stays bounded independently of the refinement depth. -/
theorem radius_bounded {L : ℕ} (hL : 2 ≤ L) (η : ℝ) {C : ℝ} (hC : 0 ≤ C) (b : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j, refineRadius L η C b j ≤ M := by
  let r := (L : ℝ)⁻¹
  let a := fun j : ℕ => C*r^j*((j : ℝ)+4+|Real.log η|)
  have hr : ‖r‖ < 1 := by
    have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r)]
    exact inv_lt_one_of_one_lt₀ hL'
  have ha (j) : 0 ≤ a j := by dsimp [a, r]; positivity
  have hsa : Summable a := by
    have hlinear := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left C
    have hconstant := (summable_geometric_of_norm_lt_one hr).mul_left
      (C*(4+|Real.log η|))
    apply (hlinear.add hconstant).congr
    intro j
    dsimp [a]
    ring
  let M := Real.exp (∑' j, a j)*((b : ℝ)+1)
  have hM (j) : refineRadius L η C b j+1 ≤ M :=
    le_exp_tsum_of_le_step (x := fun j => refineRadius L η C b j+1) (by
      rw [refineRadius]
      positivity) ha hsa (radius_step L b · η hC) j
  refine ⟨M, ?_, fun j => ?_⟩
  · have := hM 0
    rw [refineRadius] at this
    linarith [Nat.cast_nonneg (α := ℝ) b]
  · linarith [hM j]

end SigmaModel.DelRefinementEstimates
