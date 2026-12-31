module

public import Phi44.Proofs.S12.Transfers.VectorEnergy
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Integrating the centered bound

Two Cauchy–Schwarz inequalities give the fourth powers in (T1),
paper lines 4064–4068. All real integrals here are integrable.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Transfers

private theorem lintegral_sqrt_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {n q : X → ℝ} (hn : Integrable n μ) (hq : Integrable q μ)
    (hn₀ : ∀ x, 0 ≤ n x) (hq₀ : ∀ x, 0 ≤ q x) :
    (∫⁻ x, ENNReal.ofReal (Real.sqrt (n x) * Real.sqrt (q x)) ∂μ) ≤
      ENNReal.ofReal (Real.sqrt (∫ x, n x ∂μ) * Real.sqrt (∫ x, q x ∂μ)) := by
  let half : ℝ := 1 / 2
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have he {a : ℝ} (h : 0 ≤ a) : ENNReal.ofReal (Real.sqrt a) = ENNReal.ofReal a ^ half := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg h (by norm_num)]
  have hs (a : ℝ≥0∞) : (a ^ half) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num [half]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hh
    (hn.aestronglyMeasurable.aemeasurable.ennreal_ofReal.pow_const half)
    (hq.aestronglyMeasurable.aemeasurable.ennreal_ofReal.pow_const half)
  simp only [Pi.mul_apply, ENNReal.rpow_ofNat, hs] at h
  simp_rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), he (hn₀ _), he (hq₀ _),
    he (integral_nonneg hn₀), he (integral_nonneg hq₀)]
  rw [ofReal_integral_eq_lintegral_ofReal hn (ae_of_all _ hn₀),
    ofReal_integral_eq_lintegral_ofReal hq (ae_of_all _ hq₀)]
  exact h

private theorem fourth_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]
  norm_num

/-- Conditional Cauchy–Schwarz integrated over the terminal marginal. -/
public theorem integrate_transfer {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {U : X → ℂ} (hU : Integrable U μ)
    {n q : X → ℝ} (hn : Integrable n μ) (hq : Integrable q μ)
    (hn₀ : ∀ x, 0 ≤ n x) (hq₀ : ∀ x, 0 ≤ q x)
    {B : X → ℝ≥0∞} (hB : AEMeasurable B μ)
    {K E F : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hQ : (∫ x, q x ∂μ) ≤ E) (hBF : (∫⁻ x, B x ∂μ) = ENNReal.ofReal F)
    (h : ∀ᵐ x ∂μ, ‖U x‖ₑ ^ 2 ≤ ENNReal.ofReal (K * (Real.sqrt (n x) * Real.sqrt (q x))) * B x) :
    ‖∫ x, U x ∂μ‖ ≤ Real.sqrt K * E ^ (1 / 4 : ℝ) *
      (∫ x, n x ∂μ) ^ (1 / 4 : ℝ) * Real.sqrt F := by
  have hnI : 0 ≤ ∫ x, n x ∂μ := integral_nonneg hn₀
  have h₀ : AEMeasurable (fun x => ENNReal.ofReal (K * (Real.sqrt (n x) * Real.sqrt (q x)))) μ :=
    ((Real.continuous_sqrt.measurable.comp_aemeasurable hn.aestronglyMeasurable.aemeasurable).mul
      (Real.continuous_sqrt.measurable.comp_aemeasurable hq.aestronglyMeasurable.aemeasurable)).const_mul K
      |>.ennreal_ofReal
  have hL : (∫⁻ x, ENNReal.ofReal (K * (Real.sqrt (n x) * Real.sqrt (q x))) ∂μ) ≤
      ENNReal.ofReal (K * (Real.sqrt (∫ x, n x ∂μ) * Real.sqrt E)) := by
    simp_rw [ENNReal.ofReal_mul hK]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply mul_le_mul_right
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt (∫ x, n x ∂μ) * Real.sqrt (∫ x, q x ∂μ)) :=
        lintegral_sqrt_mul μ hn hq hn₀ hq₀
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _))
  have hh := integral_sq_le μ U hU h₀ hB h
  rw [hBF] at hh
  have hh := hh.trans (mul_le_mul_left hL _)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)] at hh
  have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hF, fourth_sq hnI, fourth_sq hE]
  exact hh.trans_eq (by ring)

end Phi44.Proofs.Transfers
