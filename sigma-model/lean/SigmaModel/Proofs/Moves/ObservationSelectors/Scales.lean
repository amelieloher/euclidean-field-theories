module

public import SigmaModel.Proofs.Moves.IncrementDiff.Proof
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Difference scales for CompactObservationSelectors
P2:L1732–1738.

The retraction margin can be chosen proportional to 1 + log b. The corresponding time
step gives a polynomial bound on the denominator as well as the required approximation error.
-/

public section

namespace SigmaModel.CompactObservationSelectors

/-- A logarithmic retraction margin has a polynomially small difference step. -/
theorem difference_step {agr : ℝ} (hagr : 0 < agr) (s₀ : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    let s := s₀ + ⌈3 / agr * (1 + Real.log b)⌉₊
    let v := Real.exp (-agr * s / 3)
    s₀ ≤ s ∧
    Real.exp (-(agr * (s₀ + 1) / 3 + 1)) / b ≤ v ∧
    v ≤ b⁻¹ := by
  intro s v
  let u := 3 / agr * (1 + Real.log b)
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb
  have hbn : 0 < b := zero_lt_one.trans_le hb
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hlo : u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
  have hhi : (⌈u⌉₊ : ℝ) < u + 1 := Nat.ceil_lt_add_one hu
  have has : agr * u = 3 * (1 + Real.log b) := by
    dsimp [u]
    field_simp
  have he₁ : -agr * (s : ℝ) / 3 ≤ -Real.log b := by
    change -agr * ((s₀ + ⌈u⌉₊ : ℕ) : ℝ) / 3 ≤ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hlo hagr.le, Nat.cast_nonneg (α := ℝ) s₀]
  have he₂ : -(agr * ((s₀ : ℝ) + 1) / 3 + 1) - Real.log b ≤ -agr * (s : ℝ) / 3 := by
    change _ ≤ -agr * ((s₀ + ⌈u⌉₊ : ℕ) : ℝ) / 3
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hhi.le hagr.le]
  refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
  · rw [← Real.exp_log hbn, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr he₂
  · rw [← Real.exp_log hbn, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr he₁

end SigmaModel.CompactObservationSelectors
