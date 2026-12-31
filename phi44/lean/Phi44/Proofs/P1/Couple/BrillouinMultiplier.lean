module

public import Phi44.Proofs.P1.Couple.DensityMultiplier
public import Phi44.Proofs.P1.Couple.EvenDensity
public import Phi44.Proofs.P1.Couple.TestWeight
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The covariance change on the original coupling, in the coordinates
and normalization used in paper lines 3356–3360. -/

namespace Phi44.Proofs

open MeasureTheory UnitAddTorus Complex
open scoped ENNReal ComplexConjugate

private theorem cos_integrable {G : (Fin 4 → ℝ) → ℝ}
    (hG : IntegrableOn G brillouinZone) (x : Site) :
    IntegrableOn (fun p => Real.cos (momentumDot p x) * G p) brillouinZone := by
  have hc : Continuous (fun p => Real.cos (momentumDot p x)) := by unfold momentumDot; fun_prop
  exact hG.bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall fun p => Real.abs_cos_le_one _)

private theorem cos_integral_symmetrize {G : (Fin 4 → ℝ) → ℝ}
    (hG : IntegrableOn G brillouinZone) (x : Site) :
    (∫ p in brillouinZone, Real.cos (momentumDot p x) * ((G p + G (-p)) / 2)) =
      ∫ p in brillouinZone, Real.cos (momentumDot p x) * G p := by
  let f (p : Fin 4 → ℝ) := Real.cos (momentumDot p x) * G p
  have hf : Integrable f (volume.restrict brillouinZone) := cos_integrable hG x
  have hn : (fun p => Real.cos (momentumDot p x) * G (-p)) = f ∘ Neg.neg := by
    funext p
    have hh : momentumDot (-p) x = -momentumDot p x := by
      simp only [momentumDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    simp only [Function.comp_apply, f, hh, Real.cos_neg]
  have hfneg : IntegrableOn (f ∘ Neg.neg) brillouinZone :=
    coupling_brillouin_neg.integrable_comp_of_integrable hf
  have he : MeasurePreserving (MeasurableEquiv.neg (Fin 4 → ℝ))
      (volume.restrict brillouinZone) (volume.restrict brillouinZone) := coupling_brillouin_neg
  simp_rw [← mul_div_assoc, mul_add]
  rw [integral_div]
  change ((∫ p in brillouinZone, f p + Real.cos (momentumDot p x) * G (-p)) / 2) = _
  simp_rw [show ∀ p, Real.cos (momentumDot p x) * G (-p) = (f ∘ Neg.neg) p from congrFun hn]
  rw [integral_add hf hfneg]
  have hcomp : (∫ p in brillouinZone, (f ∘ Neg.neg) p) = ∫ p in brillouinZone, f p :=
    he.integral_comp' f
  rw [hcomp]
  change (_ + _) / 2 = ∫ p in brillouinZone, f p
  ring

private theorem free_density_even (ν : ℝ) (p : Fin 4 → ℝ) :
    (ν * latticeSymbol (-p))⁻¹ = (ν * latticeSymbol p)⁻¹ := by
  simp only [latticeSymbol, Pi.neg_apply, Real.cos_neg]

private theorem bare_weight_even (g : ℝ) (p : Fin 4 → ℝ) :
    (latticeSymbol (-p))⁻¹ * ((g⁻¹ + Real.log (2 + (euclidNorm (-p))⁻¹)) ^ 2)⁻¹ =
      (latticeSymbol p)⁻¹ * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹ := by
  simp only [latticeSymbol, euclidNorm, Pi.neg_apply, Real.cos_neg, neg_sq]

private theorem critical_cos_coefficient {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (x : Site) :
    (2 * Real.pi)⁻¹ ^ 4 * (∫ p in brillouinZone, Real.cos (momentumDot p x) * G p) = twoPoint g x := by
  have hI : IntegrableOn (fun p => exp (I * (momentumDot p x : ℂ)) * (G p : ℂ)) brillouinZone := by
    have hc : Continuous (fun p => exp (I * (momentumDot p x : ℂ))) := by unfold momentumDot; fun_prop
    have hm := continuous_ofReal.comp_aestronglyMeasurable hG.1.aestronglyMeasurable
    refine hG.1.norm.mono' (hc.aestronglyMeasurable.mul hm) (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_exp_I_mul_ofReal, Complex.norm_real, one_mul, Real.norm_eq_abs]
  have hr := congrArg Complex.re (hG.2.2 x)
  have he := integral_re hI
  change (∫ p in brillouinZone, (exp (I * (momentumDot p x : ℂ)) * (G p : ℂ)).re) =
    (∫ p in brillouinZone, exp (I * (momentumDot p x : ℂ)) * (G p : ℂ)).re at he
  rw [ofReal_re, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, ← he] at hr
  simpa only [Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    mul_comm I, exp_ofReal_mul_I_re] using hr.symm

/-- The covariance-matched Gaussian in a stationary coupling can be changed
to the free field once its critical spectral density has the bounds of
lines 3356–3360. The output is on the original coupling space. -/
public theorem coupling_change_brillouin_density
    (P : Measure (Field × Field × Field)) [IsProbabilityMeasure P] (hP : IsShiftInvariant P)
    {g ν c A : ℝ} (hg : 0 < g) (hν : 0 < ν) (hc : 0 < c)
    {G : (Fin 4 → ℝ) → ℝ} (hG : IsCriticalSpectralDensity g G)
    (hInv : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone)
    (hG₀ : ∀ᵐ p ∂volume.restrict brillouinZone, 0 < latticeSymbol p ∧ c / latticeSymbol p ≤ G p)
    (hgap : ∀ᵐ p ∂volume.restrict brillouinZone,
      (√(G p) - √((ν * latticeSymbol p)⁻¹)) ^ 2 ≤
        A / latticeSymbol p * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹)
    (hGauss : IsCenteredGaussianField (P.map fun t => t.2.2) (fun x y => twoPoint g (x - y))) :
    ∃ Y : Field × Field × Field → Field, Measurable Y ∧
      (∀ y : Site, (Y ∘ shiftTriple y) =ᵐ[P] shiftField y ∘ Y) ∧
      IsCenteredGaussianField (P.map Y) (fun x y => ν⁻¹ * latticeGreen (x - y)) ∧
      ∀ v : Site →₀ ℝ,
        Integrable (fun t => finsuppPairing v (t.2.2 - Y t) ^ 2) P ∧
        (∫ t, finsuppPairing v (t.2.2 - Y t) ^ 2 ∂P) ≤
          A * ((2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone, coupling_testWeight g v p) := by
  let D (p : Fin 4 → ℝ) := (ν * latticeSymbol p)⁻¹
  let Gs (p : Fin 4 → ℝ) := (G p + G (-p)) / 2
  have hD : IntegrableOn D brillouinZone := by
    simp only [D, mul_inv]
    exact hInv.const_mul _
  have hGs : IntegrableOn Gs brillouinZone :=
    (hG.1.add (coupling_brillouin_neg.integrable_comp_of_integrable hG.1)).div_const _
  obtain ⟨H, hHm, hHi, hHe, hHp⟩ := coupling_exists_even_density hG.1
  obtain ⟨F, hFm, hFi, hFe, hFp⟩ := coupling_exists_even_density hD
  have hFp' : ∀ᵐ p ∂volume.restrict brillouinZone, F (covariance_momentumQuotient p) = D p := by
    filter_upwards [hFp] with p hp
    rw [hp, show D (-p) = D p from free_density_even ν p]
    ring
  have hHp' : ∀ᵐ p ∂volume.restrict brillouinZone, H (covariance_momentumQuotient p) = Gs p := hHp
  have hreflect := coupling_brillouin_neg.quasiMeasurePreserving.tendsto_ae
  have hGlower : ∀ᵐ p ∂volume.restrict brillouinZone, 0 < latticeSymbol p ∧ c / latticeSymbol p ≤ Gs p := by
    filter_upwards [hG₀, hreflect.eventually hG₀] with p hp hn
    have hω : latticeSymbol (-p) = latticeSymbol p := by simp only [latticeSymbol, Pi.neg_apply, Real.cos_neg]
    refine ⟨hp.1, ?_⟩
    rw [hω] at hn
    dsimp only [Gs]
    linarith only [hp.2, hn.2]
  have hGspos : ∀ᵐ p ∂volume.restrict brillouinZone, 0 ≤ Gs p :=
    hGlower.mono fun _ h => (div_pos hc h.1).le.trans h.2
  have hDpos : ∀ᵐ p ∂volume.restrict brillouinZone, 0 ≤ D p :=
    hGlower.mono fun _ h => inv_nonneg.mpr (mul_nonneg hν.le h.1.le)
  have hHa : ∀ᵐ q : UnitAddTorus (Fin 4), 0 < H q :=
    (covariance_ae_quotient_iff (measurableSet_lt measurable_const hHm)).mpr (by
      filter_upwards [hHp', hGlower] with p h₁ h₂
      rw [h₁]
      exact (div_pos hc h₂.1).trans_le h₂.2)
  have hFa : ∀ᵐ q : UnitAddTorus (Fin 4), 0 ≤ F q :=
    (covariance_ae_quotient_iff (measurableSet_le measurable_const hFm)).mpr (by
      filter_upwards [hFp', hDpos] with p h₁ h₂
      rwa [h₁])
  let B := √((ν * c)⁻¹)
  have hratio : ∀ᵐ q : UnitAddTorus (Fin 4), √(F q) / √(H q) ≤ B :=
    (covariance_ae_quotient_iff (measurableSet_le (hFm.sqrt.div hHm.sqrt) measurable_const)).mpr (by
      filter_upwards [hFp', hHp', hGlower] with p hf hh hg
      change √(F (covariance_momentumQuotient p)) / √(H (covariance_momentumQuotient p)) ≤ B
      rw [hf, hh]
      have hpos : 0 < Gs p := (div_pos hc hg.1).trans_le hg.2
      have hle : D p ≤ (ν * c)⁻¹ * Gs p := by
        dsimp only [D]
        rw [mul_inv ν c, mul_inv ν (latticeSymbol p), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hν.le)
        rw [← div_eq_inv_mul, le_div_iff₀ hc, ← div_eq_inv_mul]
        exact hg.2
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hpos)).mpr
        ((Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_mul (by positivity) _)))
  have hGH : coupling_spectralKernel (volume.withDensity fun p => ENNReal.ofReal (H p)) (fun _ => 1) =
      fun x y => twoPoint g (x - y) := by
    funext x y
    rw [coupling_spectralKernel_quotient hHm hGs hGspos hHp']
    change (2 * Real.pi)⁻¹ ^ 4 * (∫ p in brillouinZone, Real.cos (momentumDot p (x - y)) *
      ((G p + G (-p)) / 2)) = _
    rw [cos_integral_symmetrize hG.1]
    exact critical_cos_coefficient hG _
  have hGF : coupling_spectralKernel (volume.withDensity fun p => ENNReal.ofReal (F p)) (fun _ => 1) =
      fun x y => ν⁻¹ * latticeGreen (x - y) := by
    funext x y
    rw [coupling_spectralKernel_quotient hFm hD hDpos hFp', latticeGreen]
    simp only [D, mul_inv, div_eq_mul_inv]
    simp_rw [mul_left_comm (Real.cos _)]
    rw [integral_const_mul]
    ring
  have : IsFiniteMeasure (volume.withDensity fun p => ENNReal.ofReal (H p)) :=
    isFiniteMeasure_withDensity_ofReal hHi.2
  obtain ⟨Y, hY, hYe, hOut, hcost⟩ := coupling_change_torus_density P hP volume
    coupling_torus_preserving_neg H F hHm hFm hHi hFi hHa hFa
    (Filter.Eventually.of_forall hHe) (Filter.Eventually.of_forall hFe) hratio (hGH.symm ▸ hGauss)
  refine ⟨Y, hY, hYe, hGF ▸ hOut, fun v => ⟨(hcost v).1, ?_⟩⟩
  let test (q : UnitAddTorus (Fin 4)) := ‖v.sum (fun x c => (c : ℂ) * mFourier x q)‖ ^ 2 *
    (√(H q) - √(F q)) ^ 2
  have ha (p : Fin 4 → ℝ) :
      A / latticeSymbol p * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹ =
      A * ((latticeSymbol p)⁻¹ * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹) := by
    rw [div_eq_mul_inv, mul_assoc]
  have hbound : ∀ᵐ p ∂volume.restrict brillouinZone,
      test (covariance_momentumQuotient p) ≤ A * coupling_testWeight g v p := by
    filter_upwards [hgap, hreflect.eventually hgap, hHp', hFp'] with p h₁ h₂ hh hf
    have h₂' : (√(G (-p)) - √(D p)) ^ 2 ≤
        A / latticeSymbol p * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹ := by
      rw [ha, ← bare_weight_even]
      change (√(G (-p)) - √(D (-p))) ^ 2 ≤ _ at h₂
      rw [ha, show D (-p) = D p from free_density_even ν p] at h₂
      exact h₂
    dsimp only [test]
    rw [coupling_fourier_test_norm, hh, hf]
    have h := coupling_average_sqrt_cost h₁ h₂'
    calc
      _ ≤ ‖latticeFourier v p‖ ^ 2 *
          (A / latticeSymbol p * ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by unfold coupling_testWeight; ring
  have ht := (hcost v).2.1
  change Integrable test at ht
  have htq := (coupling_integral_quotient test ht.aestronglyMeasurable)
  have hint : IntegrableOn (fun p => A * coupling_testWeight g v p) brillouinZone :=
    (coupling_testWeight_integrable_of_inverse hg v hInv).const_mul _
  have hquot : Measurable covariance_momentumQuotient :=
    Measurable.of_eval fun i => AddCircle.measurable_mk'.comp ((measurable_pi_apply i).div_const _)
  have ht' : Integrable test ((volume.restrict brillouinZone).map covariance_momentumQuotient) := by
    rw [covariance_brillouin_quotient_map]
    exact ht.smul_measure ENNReal.ofReal_ne_top
  have hpull : IntegrableOn (fun p => test (covariance_momentumQuotient p)) brillouinZone :=
    (integrable_map_measure ht'.aestronglyMeasurable hquot.aemeasurable).mp ht'
  rw [(hcost v).2.2, htq, smul_eq_mul]
  calc
    _ ≤ (2 * Real.pi)⁻¹ ^ 4 * (∫ p in brillouinZone, A * coupling_testWeight g v p) :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hpull hint hbound) (by positivity)
    _ = _ := by rw [integral_const_mul]; ring

end Phi44.Proofs
