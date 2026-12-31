module

public import KPZ.Statements.PathMass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Sampled
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Transporting masses and sampled laws along a map of paths

Section 8.3. Suppose a measurable map `T` of paths pushes the bridge with end points `z` to the
bridge with end points `e z`, and the weight of `T X` for the transformed noise is the weight of
`X`. Then the mass with the transported end point
law `ν.map e` and path factor `G` is the mass with `ν` and factor `G ∘ T`, and the sampled law is
the image of the sampled law under `id × T`. Only the joint measurability of the transformed noise
is used (Tonelli and `Measure.map`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.WeightAux

variable {η : Mollifier} {d d' v : ℝ} {l l' : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
  {ξ : NoiseSpace l → Ω → ℝ} {ξ' : NoiseSpace l' → Ω → ℝ} {I I' : Set ℝ} {s t s' t' : ℝ}
  {e : Plane × Plane → Plane × Plane} {T : Path → Path}

/-- The mass with a transported end point law. -/
theorem pathMass_transport (hd' : 0 < d') (hv : 0 ≤ v) (hl' : 0 < l')
    (hξ' : Measurable (Function.uncurry ξ')) (hI' : MeasurableSet I')
    (he : Measurable e) (hT : Measurable T)
    (hb : ∀ z : Plane × Plane,
      (bridge s t z.1 z.2).map T = bridge s' t' (e z).1 (e z).2)
    (hw : ∀ (X : Path) (ω : Ω), weight η d' v ξ' (I' ∩ Set.Icc s' t') (T X) ω =
      weight η d v ξ (I ∩ Set.Icc s t) X ω)
    (ν : Kernel Ω (Plane × Plane)) {G : Path → ℝ≥0∞} (hG : Measurable G) (ω : Ω) :
    pathMass η d' v ξ' I' s' t' (ν.map e) G ω = pathMass η d v ξ I s t ν (G ∘ T) ω := by
  unfold pathMass
  rw [Kernel.map_apply _ he, lintegral_map _ he]
  · refine lintegral_congr fun z => ?_
    rw [← hb z, lintegral_map _ hT]
    · simp only [Function.comp, hw]
    · exact (Foundations.Measurability.measurable_factor η hd' hv hl' hξ' hI' s' t' hG).comp
        (measurable_id.prodMk measurable_const)
  · exact (Foundations.Measurability.measurable_inner η hd' hv hl' hξ' hI' s' t' hG).comp
      (measurable_id.prodMk measurable_const)

/-- Pushing the mixture of bridges by `T`. -/
theorem bridgeKernel_comp_map (he : Measurable e) (hT : Measurable T)
    (hb : ∀ z : Plane × Plane,
      (bridge s t z.1 z.2).map T = bridge s' t' (e z).1 (e z).2)
    (ν : Kernel Ω (Plane × Plane)) [IsSFiniteKernel ν] :
    bridgeKernel s' t' ∘ₖ ν.map e = (bridgeKernel s t ∘ₖ ν).map T := by
  refine Kernel.ext fun ω => Measure.ext fun A hA => ?_
  rw [Kernel.map_apply _ hT, Measure.map_apply hT hA, Kernel.comp_apply' _ _ _ hA,
    Kernel.comp_apply' _ _ _ (hT hA), Kernel.map_apply _ he, lintegral_map _ he]
  · refine lintegral_congr fun z => ?_
    rw [Foundations.Measurability.bridgeKernel_apply, Foundations.Measurability.bridgeKernel_apply,
      ← Measure.map_apply hT hA, hb z]
  · exact (bridgeKernel s' t').measurable_coe hA

private theorem withDensity_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {Φ : α → β} (hΦ : Measurable Φ) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.map Φ).withDensity f = (μ.withDensity (f ∘ Φ)).map Φ := by
  ext A hA
  rw [withDensity_apply _ hA, Measure.map_apply hΦ hA, withDensity_apply _ (hΦ hA),
    ← lintegral_indicator hA, ← lintegral_indicator (hΦ hA),
    lintegral_map (hf.indicator hA) hΦ]
  refine lintegral_congr fun x => ?_
  by_cases h : Φ x ∈ A <;> simp [Set.indicator, h]

/-- The sampled law with a transported end point law is the image of the sampled law. -/
theorem pathSampledLaw_transport (hd' : 0 < d') (hv : 0 ≤ v) (hl' : 0 < l')
    (hξ' : Measurable (Function.uncurry ξ')) (hI' : MeasurableSet I')
    (he : Measurable e) (hT : Measurable T)
    (hb : ∀ z : Plane × Plane,
      (bridge s t z.1 z.2).map T = bridge s' t' (e z).1 (e z).2)
    (hw : ∀ (X : Path) (ω : Ω), weight η d' v ξ' (I' ∩ Set.Icc s' t') (T X) ω =
      weight η d v ξ (I ∩ Set.Icc s t) X ω)
    (P : Measure Ω) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] {G : Path → ℝ≥0∞}
    (hG : Measurable G) :
    pathSampledLaw η d' v P ξ' I' s' t' (ν.map e) G =
      (pathSampledLaw η d v P ξ I s t ν (G ∘ T)).map (Prod.map id T) := by
  have : IsMarkovKernel (ν.map e) := Kernel.IsMarkovKernel.map ν he
  have hmass := pathMass_transport hd' hv hl' hξ' hI' he hT hb hw ν hG (η := η) (d := d)
    (ξ := ξ) (I := I) (s := s) (t := t)
  have hΦ : Measurable (Prod.map (id : Ω → Ω) T) := measurable_id.prodMap hT
  have hdens := Foundations.Measurability.measurable_density η hd' hv hl' hξ' hI' s' t'
    (ν.map e) hG
  unfold pathSampledLaw
  rw [bridgeKernel_comp_map he hT hb ν]
  by_cases hP : SFinite P
  · rw [Measure.compProd_map hT, withDensity_map_eq _ hΦ hdens]
    congr 2
    funext p
    simp only [Function.comp, Prod.map, id, hmass, hw]
  · simp [Measure.compProd_of_not_sfinite _ _ hP]

end KPZ.WeightAux
