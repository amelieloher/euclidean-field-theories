module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Local oscillations under weak convergence

The compact-open modulus estimates follow directly
from the closed-set inequality for weak convergence.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

variable {E F : Type*} [PseudoMetricSpace E] [LocallyCompactSpace E] [PseudoMetricSpace F]

private theorem isClosed_large_oscillation {K : Set E} (hK : IsCompact K) (δ ε : ℝ) :
    IsClosed {f : C(E, F) | ∃ x ∈ K, ∃ y ∈ K, dist x y ≤ δ ∧ ε ≤ dist (f x) (f y)} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T : Set (C(E, F) × (K × K)) :=
    {p | dist (p.2.1 : E) p.2.2 ≤ δ ∧ ε ≤ dist (p.1 p.2.1) (p.1 p.2.2)}
  have hT : IsClosed T := by
    have h₁ : Continuous fun p : C(E, F) × (K × K) => dist (p.2.1 : E) p.2.2 := by fun_prop
    have h₂ : Continuous fun p : C(E, F) × (K × K) => dist (p.1 p.2.1) (p.1 p.2.2) := by
      fun_prop
    exact (isClosed_le h₁ continuous_const).inter (isClosed_le continuous_const h₂)
  convert isClosedMap_fst_of_compactSpace T hT using 1
  ext f
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hf⟩
    exact ⟨(f, ⟨x, hx⟩, ⟨y, hy⟩), ⟨hxy, hf⟩, rfl⟩
  · rintro ⟨⟨g, x, y⟩, ⟨hxy, hf⟩, rfl⟩
    exact ⟨x, x.2, y, y.2, hxy, hf⟩

/-- On a fixed compact set, a sequence converging in law in the compact-open topology
has small oscillation below a sufficiently small deterministic distance. -/
public theorem eventually_measure_large_oscillation_lt [SigmaCompactSpace E]
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    [MeasurableSpace Ω'] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ i, Ω i → C(E, F)} {Z : Ω' → C(E, F)}
    (hX : TendstoInDistribution X atTop Z μ ν) {K : Set E} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ δ > 0, ∀ᶠ n in atTop, μ n {ω | ∃ x ∈ K, ∃ y ∈ K,
      dist x y ≤ δ ∧ ε ≤ dist (X n ω x) (X n ω y)} < p := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let A (n : ℕ) : Set C(E, F) :=
    {f | ∃ x ∈ K, ∃ y ∈ K, dist x y ≤ r n ∧ ε ≤ dist (f x) (f y)}
  have hA (n : ℕ) : IsClosed (A n) := isClosed_large_oscillation hK _ _
  have hanti : Antitone A := by
    intro n m hnm f hf
    obtain ⟨x, hx, y, hy, hxy, hf⟩ := hf
    have hr : r m ≤ r n := by
      dsimp [r]
      gcongr
    exact ⟨x, hx, y, hy, hxy.trans hr, hf⟩
  have hint : ⋂ n, A n = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun f hf => ?_
    have hUC := hK.uniformContinuousOn_of_continuous f.continuous.continuousOn
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
    have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n, hn⟩ := (hr.eventually_lt_const hδ).exists
    obtain ⟨x, hx, y, hy, hxy, hbad⟩ := mem_iInter.mp hf n
    exact hbad.not_gt (hmod x hx y hy (hxy.trans_lt hn))
  have hmeasure : Tendsto (fun n => (ν.map Z) (A n)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := ν.map Z)
      (fun n => (hA n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, hint, measure_empty] using this
  obtain ⟨m, hm⟩ := (hmeasure.eventually_lt_const hp).exists
  let : PseudoMetricSpace C(E, F) := pseudoMetrizableSpacePseudoMetric _
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto (hA m)
  refine ⟨r m, by dsimp [r]; positivity, ?_⟩
  have hb := eventually_lt_of_limsup_lt (hlim.trans_lt hm)
  filter_upwards [hb] with n hn
  change (μ n).map (X n) (A m) < p at hn
  rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n) (hA m).measurableSet] at hn
  exact hn

end KPZ.DerivativeProof
