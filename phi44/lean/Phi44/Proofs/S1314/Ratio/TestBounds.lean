module

public import Phi44.Defs.S12.WeakCalculus
import Phi44.Proofs.S1314.Ratio.TestAlgebra

/-!
# Bounds after the normalized tested identity

The older response costs its length ratio, the averaged gradient
costs its multiscale decay, and the difference in the two source weights
is multiplied by a finite-volume term.
-/

namespace Phi44.Proofs.Ratio

/-- Scalar norm bound for the right side of the normalized tested equation. -/
public theorem test_error_bound {D O A P : ℂ} {L t a a' q R r γ K K₀ K₁ K₂ : ℝ}
    (hL : 0 ≤ L) (ht : 0 < t) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hq : 0 < q)
    (hR : 0 < R)
    (hD : t * ‖D‖ ≤ γ) (hO : ‖O‖ ≤ K * K₀ * q * r)
    (hA : t * ‖A‖ ≤ K * K₁ * q) (hP : t * ‖P‖ ≤ K * K₂ * q) :
    ‖(t : ℂ) * D + O / ((a' : ℂ) * (q : ℂ) * (R : ℂ)) -
      ((L : ℂ) * (t : ℂ) / ((a' : ℂ) * (q : ℂ))) * A +
      ((L : ℂ) * (t : ℂ) / (q : ℂ)) * ((a : ℂ)⁻¹ - (a' : ℂ)⁻¹) * P‖ ≤
      γ + K * (K₀ * (r / R) + L * (K₁ + K₂)) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have ha₀' : 0 < a' := zero_lt_one.trans_le ha'
  have hinv : |a⁻¹ - (a')⁻¹| ≤ 1 := by
    have h₁ := inv_nonneg.mpr ha₀.le
    have h₂ := inv_nonneg.mpr ha₀'.le
    have h₃ := inv_le_one_of_one_le₀ ha
    have h₄ := inv_le_one_of_one_le₀ ha'
    exact abs_le.mpr ⟨by linarith only [h₁, h₄], by linarith only [h₃, h₂]⟩
  have hOld : ‖O / ((a' : ℂ) * (q : ℂ) * (R : ℂ))‖ ≤ K * K₀ * (r / R) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha₀', abs_of_pos hq, abs_of_pos hR]
    calc
      _ ≤ ‖O‖ / (q * R) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) ha')
      _ ≤ (K * K₀ * q * r) / (q * R) := div_le_div_of_nonneg_right hO (by positivity)
      _ = _ := by field_simp
  have hAvg : ‖((L : ℂ) * (t : ℂ) / ((a' : ℂ) * (q : ℂ))) * A‖ ≤ L * K * K₁ := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hL, abs_of_pos ht, abs_of_pos ha₀', abs_of_pos hq]
    calc
      _ ≤ (L * t / q) * ‖A‖ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hq (le_mul_of_one_le_left hq.le ha')) (norm_nonneg _)
      _ = (L / q) * (t * ‖A‖) := by ring
      _ ≤ (L / q) * (K * K₁ * q) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by field_simp
  have hPred : ‖((L : ℂ) * (t : ℂ) / (q : ℂ)) * ((a : ℂ)⁻¹ - (a' : ℂ)⁻¹) * P‖ ≤ L * K * K₂ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, norm_mul, norm_mul,
      norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL,
      abs_of_pos ht, abs_of_pos hq]
    calc
      _ ≤ (L * t / q) * ‖P‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hinv) (norm_nonneg _)
      _ = (L / q) * (t * ‖P‖) := by ring
      _ ≤ (L / q) * (K * K₂ * q) := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = _ := by field_simp
  have hFirst : ‖(t : ℂ) * D‖ ≤ γ := by
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  refine (norm_add_le ..).trans ?_
  have h := (norm_sub_le ((t : ℂ) * D + O / ((a' : ℂ) * (q : ℂ) * (R : ℂ)))
    (((L : ℂ) * (t : ℂ) / ((a' : ℂ) * (q : ℂ))) * A)).trans (add_le_add (norm_add_le ..) le_rfl)
  nlinarith only [h, hOld, hAvg, hPred, hFirst]

end Phi44.Proofs.Ratio
