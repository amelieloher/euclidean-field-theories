module

public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Cauchy–Schwarz and iteration of square-root bounds

Two elementary tools for Step 6 of the proof of Lemma 8.5: the Cauchy–Schwarz
inequality for lower integrals of `[0, ∞]`-valued functions, and the iteration of the one-step
bounds `x_{m+1} ≤ K x_m^{1/2}` into `x_k ≤ K² x_0^{2^{-k}}`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.RemovalEvents

/-- Cauchy–Schwarz for lower integrals. -/
theorem sq_lintegral_mul_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {u v : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∫⁻ x, u x * v x ∂μ) ^ 2 ≤ (∫⁻ x, u x ^ 2 ∂μ) * ∫⁻ x, v x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hu hv
  have h2 := pow_le_pow_left' h 2
  rw [mul_pow] at h2
  simp only [Pi.mul_apply, ENNReal.rpow_two, one_div] at h2
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast ((∫⁻ x, v x ^ 2 ∂μ) ^ (2⁻¹ : ℝ)),
    ← ENNReal.rpow_natCast ((∫⁻ x, u x ^ 2 ∂μ) ^ (2⁻¹ : ℝ)), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at h2
  norm_num at h2
  exact h2

/-- One-step bounds `x_{m+1} ≤ K x_m^{1/2}` iterate to `x_k ≤ K² x_0^{2^{-k}}`. -/
theorem iterate_sqrt_bound (x : ℕ → ℝ≥0∞) {K : ℝ≥0∞} (hK : 1 ≤ K) (k : ℕ)
    (h : ∀ m < k, x (m + 1) ≤ K * x m ^ (2⁻¹ : ℝ)) :
    x k ≤ K ^ 2 * x 0 ^ ((2 : ℝ)⁻¹ ^ k) := by
  induction k with
  | zero => simpa using le_mul_of_one_le_left' (one_le_pow₀ hK)
  | succ k ih =>
    have ih := ih fun m hm => h m (Nat.lt_succ_of_lt hm)
    have hK2 : (K ^ 2) ^ (2⁻¹ : ℝ) = K := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    refine (h k (Nat.lt_succ_self k)).trans ?_
    calc K * x k ^ (2⁻¹ : ℝ) ≤ K * (K ^ 2 * x 0 ^ ((2 : ℝ)⁻¹ ^ k)) ^ (2⁻¹ : ℝ) := by
          gcongr
      _ = K ^ 2 * x 0 ^ ((2 : ℝ)⁻¹ ^ (k + 1)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hK2, ← ENNReal.rpow_mul,
            pow_succ' (2 : ℝ)⁻¹ k, mul_comm ((2 : ℝ)⁻¹ ^ k)]
          ring

/-- `x² ≤ K y` gives `x ≤ K y^{1/2}` when `K ≥ 1`. -/
theorem le_mul_rpow_half_of_sq_le {x y K : ℝ≥0∞} (hK : 1 ≤ K) (h : x ^ 2 ≤ K * y) :
    x ≤ K * y ^ (2⁻¹ : ℝ) := by
  have h1 : x = (x ^ 2) ^ (2⁻¹ : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc x = (x ^ 2) ^ (2⁻¹ : ℝ) := h1
    _ ≤ (K * y) ^ (2⁻¹ : ℝ) := by gcongr
    _ = K ^ (2⁻¹ : ℝ) * y ^ (2⁻¹ : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ ≤ K * y ^ (2⁻¹ : ℝ) := by
      gcongr
      calc K ^ (2⁻¹ : ℝ) ≤ K ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le hK (by norm_num)
        _ = K := ENNReal.rpow_one K

end KPZ.RemovalEvents
