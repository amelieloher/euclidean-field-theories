module

public import KPZ.Defs.SHF.LimitPoint
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Moving limits in law along measure-preserving maps

Convergence in law only sees the law of the limit. If `f : (Ω', Q) → (Ω₀, P₀)` preserves the
measures, a limit `Y` on `(Ω₀, P₀)` may be replaced by `Y ∘ f` on `(Ω', Q)`; in particular a flow
`Z` on `Ω₀` read on a product space through a coordinate keeps the properties "random flow",
"limit point" and "limit along".
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace KPZ.SHF.StationaryProof

variable {Ω₀ Ω' : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω'] {P₀ : Measure Ω₀}
  {Q : Measure Ω'} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q] {f : Ω' → Ω₀}

/-- A limit in law may be read through a measure-preserving map. -/
public theorem tendstoInDistribution_comp_limit {ι E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {X : ∀ i, Ω i → E}
    {l : Filter ι} {Y : Ω₀ → E} (h : TendstoInDistribution X l Y P P₀)
    (hf : MeasurePreserving f Q P₀) : TendstoInDistribution X l (Y ∘ f) P Q where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := h.aemeasurable_limit.comp_quasiMeasurePreserving hf.quasiMeasurePreserving
  tendsto := by
    have hY : AEMeasurable Y (Q.map f) := hf.map_eq ▸ h.aemeasurable_limit
    have e : (⟨Q.map (Y ∘ f), inferInstance⟩ : ProbabilityMeasure E) =
        ⟨P₀.map Y, inferInstance⟩ := by
      apply Subtype.ext
      change Q.map (Y ∘ f) = P₀.map Y
      rw [← AEMeasurable.map_map_of_aemeasurable hY hf.measurable.aemeasurable, hf.map_eq]
    rw [e]
    exact h.tendsto

/-- A limit in finite-dimensional law may be read through a measure-preserving map. -/
public theorem fddTendsto_comp_limit {J : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {X : ∀ k, J → Ω k → ℝ}
    {Y : J → Ω₀ → ℝ} (h : FddTendsto P X P₀ Y) (hf : MeasurePreserving f Q P₀) :
    FddTendsto P X Q (fun j ω => Y j (f ω)) :=
  fun n j => tendstoInDistribution_comp_limit (h n j) hf

/-- The flow `Z` read through `f`. -/
@[expose] public def flowComp (Z : Flow Ω₀) (f : Ω' → Ω₀) : Flow Ω' := fun s t ω => Z s t (f ω)

/-- A limit in law of flows may be read through a measure-preserving map. -/
public theorem flowTendsto_comp_limit {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {Z : ∀ k, Flow (Ω k)}
    {Z₀ : Flow Ω₀} (h : FlowTendsto P Z P₀ Z₀) (hf : MeasurePreserving f Q P₀) :
    FlowTendsto P Z Q (flowComp Z₀ f) :=
  fddTendsto_comp_limit (Y := flowPairings Z₀) h hf

/-- A random flow read through a measurable map is a random flow. -/
public theorem isRandomFlow_comp {Z : Flow Ω₀} (hZ : IsRandomFlow Z) (hf : Measurable f) :
    IsRandomFlow (flowComp Z f) where
  measurable s t := (hZ.measurable s t).comp hf
  locallyFinite s t hst ω := hZ.locallyFinite s t hst (f ω)

/-- Being a limit along given parameters is a property of the law. -/
public theorem isLimitAlong_comp {η : Mollifier} {ε v : ℕ → ℝ} {Z : Flow Ω₀}
    (hZ : IsLimitAlong η ε v P₀ Z) (hf : MeasurePreserving f Q P₀) :
    IsLimitAlong η ε v Q (flowComp Z f) := by
  obtain ⟨N, hN⟩ := hZ
  exact ⟨N, flowTendsto_comp_limit hN hf⟩

/-- Being a reference limit point is a property of the law. -/
public theorem isRefLimitPoint_comp {η : Mollifier} {Z : Flow Ω₀} (hZ : IsRefLimitPoint η P₀ Z)
    (hf : MeasurePreserving f Q P₀) : IsRefLimitPoint η Q (flowComp Z f) := by
  obtain ⟨hr, v, hv, hv0, hlim⟩ := hZ
  exact ⟨isRandomFlow_comp hr hf.measurable, v, hv, hv0, isLimitAlong_comp hlim hf⟩

/-- Being a θ-limit point is a property of the law. -/
public theorem isLimitPoint_comp {η : Mollifier} {θ : ℝ} {Z : Flow Ω₀}
    (hZ : IsLimitPoint η θ P₀ Z) (hf : MeasurePreserving f Q P₀) :
    IsLimitPoint η θ Q (flowComp Z f) := by
  obtain ⟨Z₀, h₀, rfl⟩ := hZ
  exact ⟨flowComp Z₀ f, isRefLimitPoint_comp h₀ hf, rfl⟩

end KPZ.SHF.StationaryProof
