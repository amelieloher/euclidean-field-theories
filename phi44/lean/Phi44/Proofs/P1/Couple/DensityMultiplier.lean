module

public import Phi44.Proofs.P1.Couple.TorusMultiplier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.LIntegral

/-! Changing the spectral density by the square-root ratio in paper
lines 3356–3358. -/

namespace Phi44.Proofs

open MeasureTheory UnitAddTorus Complex
open scoped ENNReal ComplexConjugate

private theorem density_preserving_neg {X : Type*} [MeasurableSpace X] [Neg X]
    (μ : Measure X) (hμ : MeasurePreserving (Neg.neg : X → X) μ μ)
    (w : X → ℝ≥0∞) (hw : Measurable w) (he : ∀ᵐ x ∂μ, w (-x) = w x) :
    MeasurePreserving (Neg.neg : X → X) (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨hμ.measurable, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hμ.measurable]
  change (∫⁻ a, (f ∘ Neg.neg) a ∂μ.withDensity w) = _
  rw [lintegral_withDensity_eq_lintegral_mul μ hw (hf.comp hμ.measurable),
    lintegral_withDensity_eq_lintegral_mul μ hw hf]
  have h := lintegral_map (hw.mul hf) hμ.measurable (μ := μ)
  rw [hμ.map_eq] at h
  refine Eq.trans ?_ h.symm
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  change w x * f (-x) = w (-x) * f (-x)
  rw [hx]

private theorem ratio_mul_density {F H : ℝ} (hF : 0 ≤ F) (hH : 0 < H) :
    (√F / √H) ^ 2 * H = F := by
  rw [div_pow, Real.sq_sqrt hF, Real.sq_sqrt hH.le, div_mul_cancel₀ _ hH.ne']

private theorem ratio_difference_cost {F H : ℝ} (_hF : 0 ≤ F) (hH : 0 < H) :
    (1 - √F / √H) ^ 2 * H = (√H - √F) ^ 2 := by
  have hh := Real.sqrt_pos.mpr hH
  rw [show 1 - √F / √H = (√H - √F) / √H by field_simp, div_pow,
    Real.sq_sqrt hH.le, div_mul_cancel₀ _ hH.ne']

/-- The covariance kernel after multiplication by the square-root ratio is
the kernel of the new density. The cost uses the difference of the two square
roots with respect to the original base measure. -/
public theorem coupling_change_torus_density
    (P : Measure (Field × Field × Field)) [IsProbabilityMeasure P] (hP : IsShiftInvariant P)
    (μ : Measure (UnitAddTorus (Fin 4)))
    (hμ : MeasurePreserving (Neg.neg : UnitAddTorus (Fin 4) → UnitAddTorus (Fin 4)) μ μ)
    (H F : UnitAddTorus (Fin 4) → ℝ)
    (hHm : Measurable H) (hFm : Measurable F) (hHi : Integrable H μ) (hFi : Integrable F μ)
    (hHp : ∀ᵐ p ∂μ, 0 < H p) (hFp : ∀ᵐ p ∂μ, 0 ≤ F p)
    (hHe : ∀ᵐ p ∂μ, H (-p) = H p) (hFe : ∀ᵐ p ∂μ, F (-p) = F p)
    {K : ℝ} (hK : ∀ᵐ p ∂μ, √(F p) / √(H p) ≤ K)
    [((μ.withDensity fun p => ENNReal.ofReal (H p))).WeaklyRegular]
    (hG : IsCenteredGaussianField (P.map fun t => t.2.2)
      (coupling_spectralKernel (μ.withDensity fun p => ENNReal.ofReal (H p)) (fun _ => 1))) :
    ∃ Y : Field × Field × Field → Field, Measurable Y ∧
      (∀ y : Site, (Y ∘ shiftTriple y) =ᵐ[P] shiftField y ∘ Y) ∧
      IsCenteredGaussianField (P.map Y)
        (coupling_spectralKernel (μ.withDensity fun p => ENNReal.ofReal (F p)) (fun _ => 1)) ∧
      ∀ v : Site →₀ ℝ,
        Integrable (fun t => finsuppPairing v (t.2.2 - Y t) ^ 2) P ∧
        Integrable (fun p => ‖v.sum (fun x c => (c : ℂ) * mFourier x p)‖ ^ 2 *
          (√(H p) - √(F p)) ^ 2) μ ∧
        (∫ t, finsuppPairing v (t.2.2 - Y t) ^ 2 ∂P) =
          ∫ p, ‖v.sum (fun x c => (c : ℂ) * mFourier x p)‖ ^ 2 *
            (√(H p) - √(F p)) ^ 2 ∂μ := by
  let μH := μ.withDensity fun p => ENNReal.ofReal (H p)
  let μF := μ.withDensity fun p => ENNReal.ofReal (F p)
  let w (p : UnitAddTorus (Fin 4)) : ℝ := √(F p) / √(H p)
  have : IsFiniteMeasure μH := isFiniteMeasure_withDensity_ofReal hHi.2
  have hμH := density_preserving_neg μ hμ _ hHm.ennreal_ofReal (hHe.mono fun _ h => congrArg ENNReal.ofReal h)
  have hwb : ∀ᵐ p ∂μH, |w p| ≤ K := by
    rw [ae_withDensity_iff hHm.ennreal_ofReal]
    filter_upwards [hK] with p hp
    intro _
    rwa [abs_of_nonneg (by dsimp only [w]; positivity)]
  have hw : Measurable w := hFm.sqrt.div hHm.sqrt
  have hwe : ∀ᵐ p ∂μH, w (-p) = w p := by
    rw [ae_withDensity_iff hHm.ennreal_ofReal]
    filter_upwards [hHe, hFe] with p h₁ h₂
    intro _
    simp only [w, h₁, h₂]
  obtain ⟨Y, hY, hYe, hYG, hcost⟩ := coupling_apply_torus_multiplier P hP μH hμH hG w hw hwb hwe
  have hcov : coupling_spectralKernel μH w = coupling_spectralKernel μF (fun _ => 1) := by
    funext x y
    unfold coupling_spectralKernel
    change Complex.re (∫ p, _ ∂μ.withDensity _) = Complex.re (∫ p, _ ∂μ.withDensity _)
    rw [integral_withDensity_eq_integral_toReal_smul hHm.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hFm.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    apply integral_congr_ae
    filter_upwards [hHp, hFp] with p h₁ h₂
    simp only [ENNReal.toReal_ofReal h₁.le, ENNReal.toReal_ofReal h₂, ofReal_one, one_mul, map_mul, conj_ofReal,
      Complex.real_smul]
    have h := congrArg Complex.ofReal (ratio_mul_density h₂ h₁)
    simp only [ofReal_mul, ofReal_pow] at h
    change (w p : ℂ) ^ 2 * (H p : ℂ) = (F p : ℂ) at h
    linear_combination ((conj (mFourier x p)) * mFourier y p) * h
  refine ⟨Y, hY, hYe, hcov ▸ hYG, fun v => ⟨(hcost v).1, ?_, ?_⟩⟩
  · let A : ℝ := v.sum (fun _ c => |c|) ^ 2
    have hA : 0 ≤ A := sq_nonneg _
    have hb (p : UnitAddTorus (Fin 4)) :
        ‖v.sum (fun x c => (c : ℂ) * mFourier x p)‖ ≤ v.sum (fun _ c => |c|) := by
      unfold Finsupp.sum
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((ContinuousMap.norm_coe_le_norm (mFourier x) p).trans_eq mFourier_norm)
    refine ((hHi.add hFi).const_mul A).mono' (by unfold Finsupp.sum; fun_prop) ?_
    filter_upwards [hHp, hFp] with p hp hq
    have hsq : (√(H p) - √(F p)) ^ 2 ≤ H p + F p := by
      nlinarith only [Real.sq_sqrt hp.le, Real.sq_sqrt hq, mul_nonneg (Real.sqrt_nonneg (H p))
        (Real.sqrt_nonneg (F p))]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hb p) 2) hsq (sq_nonneg _) hA
  · rw [(hcost v).2]
    change (∫ p, _ ∂μ.withDensity _) = _
    rw [integral_withDensity_eq_integral_toReal_smul hHm.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hHp, hFp] with p hp hq
    rw [ENNReal.toReal_ofReal hp.le, smul_eq_mul, ← ratio_difference_cost hq hp]
    dsimp only [w]
    ring

end Phi44.Proofs
