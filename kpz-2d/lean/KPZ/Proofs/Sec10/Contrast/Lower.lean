module

import KPZ.Proofs.Common.Covariance
public import KPZ.Statements.Sec10.Contrast
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct

/-! # The covariance at zero from the independent-future contrast

The two futures use distinct coordinates of the product space
(Section 10.5, the proof of Proposition 10.8). The contrast event supplies a second-moment
lower bound.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Contrast

private theorem noiseSigma_le_projection {l : ℝ≥0∞} {Ω Ω' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P) (f : Ω' → Ω)
    (S : Set (ℝ × Plane)) :
    noiseSigma (fun h ω => ξ h (f ω)) S ≤ MeasurableSpace.comap f inferInstance := by
  refine iSup₂_le fun h _ => ?_
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨ξ h ⁻¹' B, hξ.measurable_uncurry.of_uncurry_left hB, rfl⟩

private theorem diff_product_second_moment {E Ω : Type} [MeasurableSpace E]
    [MeasurableSpace Ω] {μ : Measure E} {P : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {F : E × Ω → ℝ} (hF : MemLp F 2 (μ.prod P)) {a c : ℝ} (ha : 0 ≤ a) (_hc : 0 ≤ c)
    (he : ENNReal.ofReal c ≤ (μ.prod (P.prod P)) {q | a < F (q.1, q.2.1) - F (q.1, q.2.2)}) :
    c * a ^ 2 / 2 ≤ ∫ h, cov[fun ω => F (h, ω), fun ω => F (h, ω); P] ∂μ := by
  let Q := μ.prod (P.prod P)
  let U (q : E × (Ω × Ω)) := F (q.1, q.2.1) - F (q.1, q.2.2)
  have hp₁ := (MeasurePreserving.id μ).prod (measurePreserving_fst (μ := P) (ν := P))
  have hp₂ := (MeasurePreserving.id μ).prod (measurePreserving_snd (μ := P) (ν := P))
  have hU : MemLp U 2 Q :=
    (hF.comp_measurePreserving hp₁).sub (hF.comp_measurePreserving hp₂)
  have hint := (memLp_two_iff_integrable_sq hU.aestronglyMeasurable).1 hU
  have heq : (∫ q, U q ^ 2 ∂Q) = 2 * ∫ h, cov[fun ω => F (h, ω), fun ω => F (h, ω); P] ∂μ := by
    simpa only [Q, U, pow_two] using (KPZ.frozen_covariance_pair hF hF).2
  have hset : {q | a < U q} ⊆ {q | a ^ 2 ≤ U q ^ 2} := by
    intro q hq
    exact pow_le_pow_left₀ ha (le_of_lt hq) 2
  have hprob : c ≤ Q.real {q | a ^ 2 ≤ U q ^ 2} := by
    have hh := he.trans (measure_mono hset)
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hh
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all Q fun q => sq_nonneg (U q)) hint (a ^ 2)
  rw [heq] at hmarkov
  nlinarith only [mul_le_mul_of_nonneg_left hprob (sq_nonneg a), hmarkov]

public theorem diagonal_lower {η : Mollifier} {l : ℝ≥0∞} {d v T c : ℝ}
    {Ω Ωl : Type} [MeasurableSpace Ω] [MeasurableSpace Ωl]
    {P : Measure Ω} {Pl : Measure Ωl} [IsProbabilityMeasure P] [IsProbabilityMeasure Pl]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} {ξl : NoiseSpace l → Ωl → ℝ}
    {μ : Measure Height}
    (hcontrast : ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξ₁ ξ₂ : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξ₁ Pl →
        IsRegularWhiteNoise l ξ₂ Pl →
      ∀ H₀ : Ωl → Height, Measurable H₀ → Pl.map H₀ = μ →
      Indep (noiseSigma ξ₁ (Ici 0 ×ˢ univ)) (noiseSigma ξ₂ (Ici 0 ×ˢ univ)) Pl →
      Indep (MeasurableSpace.comap H₀ inferInstance)
        (noiseSigma ξ₁ (Ici 0 ×ˢ univ) ⊔ noiseSigma ξ₂ (Ici 0 ×ˢ univ)) Pl →
      ENNReal.ofReal c ≤ Pl {ω | twoEndedGrowthSize η d v P ξ T <
        smoothedHeight T (flow η d v ξ₁ 0 T (H₀ ω) ω) 0 -
          smoothedHeight T (flow η d v ξ₂ 0 T (H₀ ω) ω) 0})
    (hξl : IsRegularWhiteNoise l ξl Pl) (hμ : IsStationaryLaw η d v l μ) (hc : 0 ≤ c)
    (hV : MemLp (fun q : Height × Ωl => smoothedHeight T (flow η d v ξl 0 T q.1 q.2) 0)
      2 (μ.prod Pl)) :
    c * twoEndedGrowthSize η d v P ξ T ^ 2 / 2 ≤ stationaryMeanCovariance η d v μ Pl ξl T T 0 0 := by
  let : IsProbabilityMeasure μ := hμ.1
  let Q := μ.prod (Pl.prod Pl)
  let ζ₁ (f : NoiseSpace l) (q : Height × (Ωl × Ωl)) := ξl f q.2.1
  let ζ₂ (f : NoiseSpace l) (q : Height × (Ωl × Ωl)) := ξl f q.2.2
  let S := Ici (0 : ℝ) ×ˢ (univ : Set Plane)
  have hπ := (measurePreserving_snd (μ := μ) (ν := Pl.prod Pl))
  have hζ₁ : IsRegularWhiteNoise l ζ₁ Q :=
    hξl.comp_measurePreserving ((measurePreserving_fst (μ := Pl) (ν := Pl)).comp hπ)
  have hζ₂ : IsRegularWhiteNoise l ζ₂ Q :=
    hξl.comp_measurePreserving ((measurePreserving_snd (μ := Pl) (ν := Pl)).comp hπ)
  have hi : IndepFun (fun q : Height × (Ωl × Ωl) => q.2.1) (fun q => q.2.2) Q := by
    apply (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.fst.aemeasurable
      measurable_snd.snd.aemeasurable).2
    exact hπ.map_eq.trans (congrArg₂ Measure.prod
      ((measurePreserving_fst (μ := Pl) (ν := Pl)).comp hπ).map_eq.symm
      ((measurePreserving_snd (μ := Pl) (ν := Pl)).comp hπ).map_eq.symm)
  have hind : Indep (noiseSigma ζ₁ S) (noiseSigma ζ₂ S) Q :=
    indep_of_indep_of_le_left
      (indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 hi)
        (noiseSigma_le_projection hξl (fun q : Height × (Ωl × Ωl) => q.2.2) S))
      (noiseSigma_le_projection hξl (fun q : Height × (Ωl × Ωl) => q.2.1) S)
  have hfst : IndepFun (Prod.fst : Height × (Ωl × Ωl) → Height) Prod.snd Q :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hm₁ : noiseSigma ζ₁ S ≤
      MeasurableSpace.comap (Prod.snd : Height × (Ωl × Ωl) → Ωl × Ωl) inferInstance :=
    noiseSigma_le_projection
      (hξl.comp_measurePreserving (measurePreserving_fst (μ := Pl) (ν := Pl))) Prod.snd S
  have hm₂ : noiseSigma ζ₂ S ≤
      MeasurableSpace.comap (Prod.snd : Height × (Ωl × Ωl) → Ωl × Ωl) inferInstance :=
    noiseSigma_le_projection
      (hξl.comp_measurePreserving (measurePreserving_snd (μ := Pl) (ν := Pl))) Prod.snd S
  have hind₀ : Indep (MeasurableSpace.comap (Prod.fst : Height × (Ωl × Ωl) → Height) inferInstance)
      (noiseSigma ζ₁ S ⊔ noiseSigma ζ₂ S) Q :=
    indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 hfst) (sup_le hm₁ hm₂)
  have he := hcontrast _ Q ζ₁ ζ₂ hζ₁ hζ₂ Prod.fst measurable_fst
    (measurePreserving_fst (μ := μ) (ν := Pl.prod Pl)).map_eq hind hind₀
  exact diff_product_second_moment hV (by
    unfold twoEndedGrowthSize
    positivity) hc he

end KPZ.Contrast
