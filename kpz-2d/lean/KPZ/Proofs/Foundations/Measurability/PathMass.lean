module

public import KPZ.Statements.PathMass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Mean
import KPZ.Proofs.Foundations.Measurability.Sampled

/-!
# Masses and sampled laws with a path factor

Section 8.2 and Lemma 8.5. Measurability of the mass with a path factor, the probability
kernel of sampled paths, the mean of a mass of a deterministic law and integrals against the
sampled law. They follow from the joint measurability of the weight and Tonelli.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

open Foundations.Measurability

/-- **Measurability with a path factor.** -/
public theorem pathMassMeasurability : PathMassMeasurability.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ s t hst I hI ν hν G hG
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hM := measurable_pathMass η hd hv hl hm hI s t ν hG
  refine ⟨hM, fun hae => ?_⟩
  have hint := fun {A : Ω → ℝ≥0∞} (hA : Measurable A) =>
    lintegral_fst_pathSampledLaw η hd hv hl hm hI s t P ν hG hae hA
  have hprob : IsProbabilityMeasure (pathSampledLaw η d v P ξ I s t ν G) := by
    refine ⟨?_⟩
    have h := hint (A := 1) measurable_const
    simpa using h
  refine ⟨hprob, ?_, ?_⟩
  · refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply measurable_fst hA]
    have h := hint (A := A.indicator 1) (measurable_one.indicator hA)
    rw [lintegral_indicator_one hA] at h
    rw [← h, ← lintegral_indicator_one (measurable_fst hA)]
    refine lintegral_congr fun p => ?_
    rfl
  · exact exists_fiberKernel η hd hv hl hm hI s t P ν hG hae

/-- **The mean of a mass with a path factor.** -/
public theorem pathMassMean : PathMassMean.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ s t hst I hI _ ν₀ hν₀ G hG
  exact lintegral_pathMass_const η hd hv hdl hξ.toIsWhiteNoise hI s t ν₀ hG

/-- **Integrals against the sampled law with a path factor.** -/
public theorem pathSampledLawIntegral : PathSampledLawIntegral.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ s t hst I hI ν hν G hG hae F hF
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hM := measurable_pathMass η hd hv hl hm hI s t ν hG
  have hρ := measurable_density η hd hv hl hm hI s t ν hG
  have hg : Measurable fun p : Ω × Path =>
      pathMass η d v ξ I s t ν G p.1 * F p := (hM.comp measurable_fst).mul hF
  unfold pathSampledLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ hg,
    Measure.lintegral_compProd (hρ.mul hg)]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with ω ⟨h0, htop⟩
  refine lintegral_congr fun X => ?_
  simp only [Pi.mul_apply]
  rw [show (pathMass η d v ξ I s t ν G ω)⁻¹ *
      (G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)) *
      (pathMass η d v ξ I s t ν G ω * F (ω, X)) =
      ((pathMass η d v ξ I s t ν G ω)⁻¹ * pathMass η d v ξ I s t ν G ω) *
      (F (ω, X) * (G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω))) by ring,
    ENNReal.inv_mul_cancel h0 htop, one_mul]

end KPZ
