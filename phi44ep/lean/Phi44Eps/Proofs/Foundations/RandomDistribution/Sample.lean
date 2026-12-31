module

public import Phi44Eps.Proofs.Foundations.RandomDistribution.Fourier
import Phi44Eps.Proofs.Foundations.RandomDistribution.Joint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Samplewise realization of the localized process

A polynomial frequency weight makes the Fourier responses integrable in
frequency and probability. The resulting sample acts continuously on Schwartz
functions, and Fourier inversion identifies its evaluations.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace Phi44Eps.Proofs.RandomDistribution

private noncomputable def freqWeight (p : Space) : ℝ := (1 + ‖p‖) ^ 4

private theorem freqWeight_pos (p : Space) : 0 < freqWeight p := by
  unfold freqWeight
  positivity

private theorem freqWeight_continuous : Continuous freqWeight := by
  unfold freqWeight
  fun_prop

private theorem freqWeight_integrable : Integrable (fun p => (freqWeight p)⁻¹) := by
  have hd : (Module.finrank ℝ Space : ℝ) < 4 := by
    norm_num [finrank_euclideanSpace_fin]
  convert integrable_one_add_norm (μ := (volume : Measure Space)) hd using 1
  ext p
  rw [freqWeight, Real.rpow_neg (by positivity)]
  norm_num [Real.rpow_natCast]

private theorem weighted_bound (f : 𝓢(Space, ℝ)) (p : Space) :
    ‖freqWeight p * f p‖ ≤ 2 ^ 4 *
      (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) f := by
  rw [norm_mul, Real.norm_of_nonneg (freqWeight_pos p).le]
  have hfamily : schwartzSeminormFamily ℝ Space ℝ =
      (fun m => SchwartzMap.seminorm ℝ m.1 m.2) :=
    funext fun ⟨i, j⟩ => SchwartzMap.schwartzSeminormFamily_apply ℝ Space ℝ i j
  simpa only [freqWeight, norm_iteratedFDeriv_zero, hfamily] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (4, 0)) (k := 4) (n := 0) le_rfl le_rfl f p

private theorem paired_integrable {G : Space → ℝ} (hG : Integrable G)
    (f : 𝓢(Space, ℝ)) :
    Integrable (fun p => (freqWeight p * f p) * G p) := by
  let B : ℝ := 2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) f
  refine (hG.norm.const_mul B).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact ((freqWeight_continuous.mul f.continuous).aestronglyMeasurable.mul
      hG.aestronglyMeasurable)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (weighted_bound f p) (norm_nonneg _)

private noncomputable def pairing (G : Space → ℝ) (hG : Integrable G) :
    𝓢(Space, ℝ) →L[ℝ] ℝ := by
  refine SchwartzMap.mkCLMtoNormedSpace (fun f => ∫ p, (freqWeight p * f p) * G p)
    ?_ ?_ ?_
  · intro f g
    rw [← integral_add (paired_integrable hG f) (paired_integrable hG g)]
    apply integral_congr_ae (ae_of_all _ fun p => ?_)
    change (freqWeight p * (f p + g p)) * G p = _
    rw [mul_add, add_mul]
  · intro c f
    rw [RingHom.id_apply, ← integral_smul]
    apply integral_congr_ae (ae_of_all _ fun p => ?_)
    change (freqWeight p * (c * f p)) * G p = c * ((freqWeight p * f p) * G p)
    rw [mul_left_comm (freqWeight p) c, mul_assoc c]
  · refine ⟨Finset.Iic (4, 0), 2 ^ 4 * ∫ p, ‖G p‖,
      mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _)), fun f => ?_⟩
    refine (norm_integral_le_integral_norm _).trans ?_
    have hb (p : Space) : ‖(freqWeight p * f p) * G p‖ ≤
        (2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) f) * ‖G p‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (weighted_bound f p) (norm_nonneg _)
    refine (integral_mono (paired_integrable hG f).norm (hG.norm.const_mul _) hb).trans_eq ?_
    rw [integral_const_mul, mul_assoc, mul_comm
      ((Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) f), ← mul_assoc]

private theorem integral_functional_measurable {Ω : Type} [MeasurableSpace Ω]
    {G : Space × Ω → ℝ} (hG : Measurable G) :
    MeasurableSet {ω | Integrable (fun p => G (p, ω))} := by
  have hm (ω : Ω) : Measurable (fun p => G (p, ω)) :=
    hG.comp (measurable_id.prodMk measurable_const)
  convert measurableSet_lt (hG.enorm.lintegral_prod_left' (μ := volume)) measurable_const using 1
  ext ω
  exact ⟨fun h => hasFiniteIntegral_iff_enorm.mp h.2, fun h =>
    ⟨(hm ω).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr h⟩⟩

private theorem response_integrable {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Space → Lp ℝ 1 P) (hF : Continuous F)
    (B : ℝ) (hB : ∀ p, ‖F p‖ ≤ B) (b : Space → ℝ)
    (hbc : Continuous b) (hbi : Integrable b) :
    Integrable (fun p => b p • F p) :=
  (hbi.norm.mul_const B).mono' (hbc.smul hF).aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB p) (norm_nonneg _))

private noncomputable def response {Ω : Type} (G : Space × Ω → ℝ) (ω : Ω) :
    𝓢(Space, ℝ) →L[ℝ] ℝ := by
  classical
  exact if h : Integrable (fun p => G (p, ω)) then pairing _ h else 0

private theorem response_apply {Ω : Type} (G : Space × Ω → ℝ) (ω : Ω)
    (f : 𝓢(Space, ℝ)) (h : Integrable (fun p => G (p, ω))) :
    response G ω f = ∫ p, (freqWeight p * f p) * G (p, ω) := by
  rw [response, dite_eq_left h]
  rfl

private theorem scaled_measurable {Ω : Type} [MeasurableSpace Ω]
    {G : Space × Ω → ℝ} (hG : Measurable G) (f : 𝓢(Space, ℝ)) :
    Measurable (fun z : Space × Ω => (freqWeight z.1 * f z.1) * G z) :=
  (((freqWeight_continuous.mul f.continuous).measurable.comp measurable_fst).mul hG)

private theorem response_measurable {Ω : Type} [MeasurableSpace Ω]
    {G : Space × Ω → ℝ} (hG : Measurable G) (f : 𝓢(Space, ℝ)) :
    Measurable (fun ω => response G ω f) := by
  let s := {ω | Integrable (fun p => G (p, ω))}
  let g (z : Space × Ω) := (freqWeight z.1 * f z.1) * G z
  have hgm : Measurable (fun ω => ∫ p, g (p, ω)) :=
    ((scaled_measurable hG f).stronglyMeasurable.integral_prod_left' (μ := volume)).measurable
  convert hgm.indicator (integral_functional_measurable hG) using 1
  ext ω
  by_cases h : ω ∈ s
  · change response G ω f = s.indicator (fun ω => ∫ p, g (p, ω)) ω
    rw [indicator_of_mem h]
    exact response_apply G ω f h
  · rw [indicator_of_notMem h]
    change ¬ Integrable (fun p => G (p, ω)) at h
    rw [response, dite_eq_right h, zero_apply]

private theorem weighted_representation {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Space → Lp ℝ 1 P) {G : Space × Ω → ℝ}
    (hrep : ∀ p, (fun ω => G (p, ω)) =ᵐ[P] fun ω => ((freqWeight p)⁻¹ • F p : Lp ℝ 1 P) ω)
    (f : 𝓢(Space, ℝ)) (p : Space) :
    (fun ω => (freqWeight p * f p) * G (p, ω)) =ᵐ[P] fun ω => (f p • F p : Lp ℝ 1 P) ω := by
  let c := freqWeight p * f p
  have hc : c * (freqWeight p)⁻¹ = f p := by
    dsimp [c]
    rw [mul_comm (freqWeight p) (f p), mul_assoc,
      mul_inv_cancel₀ (freqWeight_pos p).ne', mul_one]
  filter_upwards [hrep p, Lp.coeFn_smul ((freqWeight p)⁻¹) (F p),
    Lp.coeFn_smul (f p) (F p)] with ω hr hw hf
  change c * G (p, ω) = (f p • F p) ω
  rw [hr, hw, hf, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc]

private theorem response_version {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Space → Lp ℝ 1 P)
    {G : Space × Ω → ℝ} (hG : Measurable G)
    (hgood : ∀ᵐ ω ∂P, Integrable (fun p => G (p, ω)))
    (hrep : ∀ p, (fun ω => G (p, ω)) =ᵐ[P] fun ω => ((freqWeight p)⁻¹ • F p : Lp ℝ 1 P) ω)
    (f : 𝓢(Space, ℝ)) (hFf : Integrable (fun p => f p • F p)) :
    (fun ω => response G ω f) =ᵐ[P] fun ω => (∫ p, f p • F p) ω := by
  have he := (integral_joint volume P hFf (scaled_measurable hG f)
    (weighted_representation P F hrep f)).2
  filter_upwards [hgood, he] with ω ho hω
  exact (response_apply G ω f ho).trans hω

private theorem exists_response {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Space → Lp ℝ 1 P)
    (hF : Continuous F) (B : ℝ) (hB : ∀ p, ‖F p‖ ≤ B) :
    ∃ A : Ω → (𝓢(Space, ℝ) →L[ℝ] ℝ),
      (∀ f, Measurable (fun ω => A ω f)) ∧
      ∀ f : 𝓢(Space, ℝ), (fun ω => A ω f) =ᵐ[P] fun ω => (∫ p, f p • F p) ω := by
  let Fw := fun p => (freqWeight p)⁻¹ • F p
  have hwc : Continuous (fun p => (freqWeight p)⁻¹) :=
    freqWeight_continuous.inv₀ (fun p => (freqWeight_pos p).ne')
  have hw : Integrable Fw := response_integrable P F hF B hB _ hwc freqWeight_integrable
  obtain ⟨G, hG, hrep⟩ := exists_joint P Fw (hwc.smul hF)
  have hp := (integral_joint volume P hw hG hrep).1
  have hgood : ∀ᵐ ω ∂P, Integrable (fun p => G (p, ω)) :=
    ((integrable_prod_iff' hp.aestronglyMeasurable).mp hp).1
  exact ⟨response G, response_measurable hG, fun f => response_version P F hG hgood hrep f
    (response_integrable P F hF B hB _ f.continuous f.integrable)⟩

private theorem map_supported_integral {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {a : ℝ} (L : supported a →L[ℝ] Lp ℝ 1 P)
    {H : Space → supported a} (hH : Integrable H) :
    (∫ p, L (H p)) = L (∫ p, H p) := by
  have instSampleSupportedComplete : CompleteSpace (supported a) := supported_complete a
  exact ContinuousLinearMap.integral_comp_comm (E := supported a) (Fₗ := Lp ℝ 1 P)
    (𝕜 := ℝ) L hH

/-- A localized process has measurable evaluations on a random continuous
linear functional on real Schwartz space. -/
public theorem local_version {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Φ : (Space → ℝ) → Ω → ℝ)
    {a : ℝ} (χ : supported a) (L : supported a →L[ℝ] Lp ℝ 1 P)
    (hL : ∀ f, (L f : Ω → ℝ) =ᵐ[P] Φ f.val) :
    ∃ A : Ω → (𝓢(Space, ℝ) →L[ℝ] ℝ), (∀ f, Measurable (fun ω => A ω f)) ∧
      ∀ f, (fun ω => A ω f) =ᵐ[P] Φ (fun x => χ.val x * f x) := by
  obtain ⟨K, hK, hLK⟩ := ContinuousLinearMap.bound (E := supported a) (F := Lp ℝ 1 P) L
  let B := K * ‖χ‖
  have hb (u : supported a) (hu : ‖u‖ ≤ ‖χ‖) : ‖L u‖ ≤ B :=
    (hLK u).trans (mul_le_mul_of_nonneg_left hu hK.le)
  obtain ⟨C, hCm, hC⟩ := exists_response P (fun p => L (cosWave χ p))
    (L.continuous.comp (cosWave_continuous χ)) B (fun p => hb _ (cosWave_norm χ p))
  obtain ⟨S, hSm, hS⟩ := exists_response P (fun p => L (sinWave χ p))
    (L.continuous.comp (sinWave_continuous χ)) B (fun p => hb _ (sinWave_norm χ p))
  let ReF := (SchwartzMap.postcompCLM Complex.reCLM).comp spectrum
  let ImF := (SchwartzMap.postcompCLM Complex.imCLM).comp spectrum
  refine ⟨fun ω => (C ω).comp ReF - (S ω).comp ImF, ?_, ?_⟩
  · exact fun f => (hCm (ReF f)).sub (hSm (ImF f))
  · intro f
    let fc := spectrum f
    let Hc := fun p => (fc p).re • cosWave χ p
    let Hs := fun p => (fc p).im • sinWave χ p
    obtain ⟨hc, hs, hInv⟩ := local_inversion χ f
    let u : supported a := (∫ p, Hc p) - (∫ p, Hs p)
    have hu : (u.val : Space → ℝ) = fun x => χ.val x * f x := funext hInv
    have hci : (∫ p, ReF f p • L (cosWave χ p)) = L (∫ p, Hc p) := by
      have hRe (p) : ReF f p = (fc p).re := SchwartzMap.postcompCLM_apply Complex.reCLM fc p
      simp_rw [hRe]
      exact (integral_congr_ae (ae_of_all _ fun p => (map_smul L (fc p).re (cosWave χ p)).symm)).trans
        (map_supported_integral L hc)
    have hsi : (∫ p, ImF f p • L (sinWave χ p)) = L (∫ p, Hs p) := by
      have hIm (p) : ImF f p = (fc p).im := SchwartzMap.postcompCLM_apply Complex.imCLM fc p
      simp_rw [hIm]
      exact (integral_congr_ae (ae_of_all _ fun p => (map_smul L (fc p).im (sinWave χ p)).symm)).trans
        (map_supported_integral L hs)
    have ha := (hC (ReF f)).sub (hS (ImF f))
    rw [hci, hsi] at ha
    have hl := hL u
    rw [hu] at hl
    have hsub := Lp.coeFn_sub (L (∫ p, Hc p)) (L (∫ p, Hs p))
    have hmap : L u = L (∫ p, Hc p) - L (∫ p, Hs p) := map_sub L _ _
    rw [← hmap] at hsub
    exact ha.trans (hsub.symm.trans hl)

end Phi44Eps.Proofs.RandomDistribution
