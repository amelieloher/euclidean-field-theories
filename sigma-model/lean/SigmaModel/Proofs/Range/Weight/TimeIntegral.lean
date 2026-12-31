module

public import SigmaModel.Proofs.Range.Weight.Norms

/-! Cauchy–Schwarz for nonnegative extended integrals and real integral bounds,
P2:L6554 and L6604–6611. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.RangeWeight

theorem half_pow_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem sq_pow_half (a : ℝ≥0∞) : (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem lintegral_two_cs {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    (∫⁻ z, f z * g z ∂ν) ≤
      (∫⁻ z, f z ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ) *
      (∫⁻ z, g z ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ) := by
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf hg

theorem lintegral_half_cs {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    (∫⁻ z, f z ^ (1 / 2 : ℝ) * g z ^ (1 / 2 : ℝ) ∂ν) ≤
      (∫⁻ z, f z ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ z, g z ∂ν) ^ (1 / 2 : ℝ) := by
  simpa only [half_pow_sq] using
    lintegral_two_cs (hf.pow_const (1 / 2 : ℝ)) (hg.pow_const (1 / 2 : ℝ))

theorem ofReal_sqrt_square (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) :
    ENNReal.ofReal (C * a ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (√C * a) := by
  rw [ENNReal.ofReal_mul hC, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_pow ha, sq_pow_half, ENNReal.ofReal_rpow_of_nonneg hC (by norm_num),
    ← Real.sqrt_eq_rpow, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

theorem integrable_integral_le_of_lintegral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {J : α → ℝ} {M : ℝ} (hJ : AEStronglyMeasurable J ν) (hn : 0 ≤ᵐ[ν] J)
    (hM : 0 ≤ M) (hb : (∫⁻ t, ENNReal.ofReal (J t) ∂ν) ≤ ENNReal.ofReal M) :
    Integrable J ν ∧ (∫ t, J t ∂ν) ≤ M := by
  have hi : Integrable J ν := by
    refine ⟨hJ, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    rw [lintegral_congr_ae (hn.mono fun t ht => Real.enorm_of_nonneg ht)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hM).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hi hn]

end SigmaModel.RangeWeight
