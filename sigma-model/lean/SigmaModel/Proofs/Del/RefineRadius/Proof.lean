module

public import SigmaModel.Statements.Del.Refinement
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# DelRefineRadius: the change radii are bounded
Target `DelRefineRadius.Stmt`; the radius recursion and its summable growth bound are at
P2:L4408–4412. Discrete Grönwall: the increment of `ℓ_j + 1` is at most `a_j (ℓ_j + 1)`
with `a_j = C L^(-j) (j + 4 + |log η|)`, which is summable.
-/

public section

namespace SigmaModel

namespace DelRefineRadius

open Del

/-- The radii are nonnegative. -/
private theorem nonneg (L b : ℕ) (η : ℝ) {C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    0 ≤ refineRadius L η C b j := by
  induction j with
  | zero => exact Nat.cast_nonneg b
  | succ j ih =>
    have := Real.log_nonneg (show 1 ≤ 2 + refineRadius L η C b j by linarith)
    rw [refineRadius]
    positivity

/-- One step of the recursion, as a multiplicative increment of `ℓ_j + 1`. -/
private theorem step (L b j : ℕ) (η : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    refineRadius L η C b (j+1) + 1 ≤
      (refineRadius L η C b j + 1) *
        Real.exp (C * ((L : ℝ)⁻¹)^j * ((j : ℝ) + 4 + |Real.log η|)) := by
  set l := refineRadius L η C b j with hl
  have hl0 : 0 ≤ l := nonneg L b η hC j
  have ha : 0 ≤ C * ((L : ℝ)⁻¹)^j := by positivity
  have hlog : Real.log (2+l) ≤ 1+l := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2+l by linarith)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
  rw [refineRadius, ← hl, zpow_neg, zpow_natCast, ← inv_pow, Nat.cast_succ]
  have hb : 0 ≤ (j : ℝ) + 3 + |Real.log η| := by positivity
  nlinarith [mul_nonneg (mul_nonneg ha hl0) hb, mul_le_mul_of_nonneg_left hlog ha]

/-- The multiplicative increments are summable. -/
private theorem summable_increment {L : ℕ} (hL : 2 ≤ L) (C A : ℝ) :
    Summable fun j : ℕ => C * ((L : ℝ)⁻¹)^j * ((j : ℝ) + 4 + A) := by
  have hr : ‖(L : ℝ)⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < L by omega))
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left C
  have h₀ := (summable_geometric_of_norm_lt_one hr).mul_left (C * (4 + A))
  exact (h₁.add h₀).congr fun j => by ring

end DelRefineRadius

/-- The radius recursion `Del.refineRadius` stays below a positive constant at every depth. -/
theorem DelRefineRadius.proof : DelRefineRadius.Stmt := by
  intro L hL η C b₁ _ hC
  set a := fun j : ℕ => C * ((L : ℝ)⁻¹)^j * ((j : ℝ) + 4 + |Real.log η|) with ha
  have ha0 (j : ℕ) : 0 ≤ a j := by rw [ha]; positivity
  have hs : Summable a := DelRefineRadius.summable_increment hL C _
  have hpartial (j : ℕ) : Del.refineRadius L η C b₁ j + 1 ≤
      ((b₁ : ℝ) + 1) * Real.exp (∑ i ∈ Finset.range j, a i) := by
    induction j with
    | zero => simp [Del.refineRadius]
    | succ j ih =>
      rw [Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
      exact (DelRefineRadius.step L b₁ j η hC.le).trans
        (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
  refine ⟨((b₁ : ℝ) + 1) * Real.exp (∑' i, a i), by positivity, fun j => ?_⟩
  have h : Real.exp (∑ i ∈ Finset.range j, a i) ≤ Real.exp (∑' i, a i) :=
    Real.exp_le_exp.mpr (hs.sum_le_tsum _ fun i _ => ha0 i)
  linarith [hpartial j, mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (b₁ : ℝ) + 1 by positivity)]

end SigmaModel
