module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Convergence together on varying probability spaces -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ

/-- A perturbation whose distance tends to zero in probability preserves a distributional
limit, even when the probability space varies with the index. -/
public theorem tendstoInDistribution_of_dist_varying
    {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    [MeasurableSpace Ω'] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X Y : ∀ i, Ω i → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X l Z μ ν) (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hclose : ∀ δ > 0, Tendsto (fun i => μ i {ω | δ < dist (Y i ω) (X i ω)}) l (𝓝 0)) :
    TendstoInDistribution Y l Z μ ν := by
  refine ⟨hY, hX.aemeasurable_limit, tendsto_of_forall_isClosed_limsup_le' ?_⟩
  intro F hF
  change l.limsup (fun i => (μ i).map (Y i) F) ≤ ν.map Z F
  have hthick := tendsto_measure_cthickening_of_isClosed (μ := ν.map Z)
    ⟨1, one_pos, measure_ne_top _ _⟩ hF
  apply le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) tendsto_const_nhds
    (hthick.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  have hclosed : IsClosed (Metric.cthickening δ F) := Metric.isClosed_cthickening
  let a := fun i => (μ i).map (X i) (Metric.cthickening δ F)
  let b := fun i => μ i {ω | δ < dist (Y i ω) (X i ω)}
  have ha : l.limsup a ≤ ν.map Z (Metric.cthickening δ F) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto hclosed
  have hle (i : ι) : (μ i).map (Y i) F ≤ a i + b i := by
    rw [Measure.map_apply_of_aemeasurable (hY i) hF.measurableSet]
    dsimp [a, b]
    rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable i) hclosed.measurableSet]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hω
    by_cases hw : δ < dist (Y i ω) (X i ω)
    · exact Or.inr hw
    · exact Or.inl (Metric.mem_cthickening_of_dist_le (X i ω) (Y i ω) δ F hω
        (by rwa [dist_comm, ← not_lt]))
  refine le_of_forall_gt fun c hc => ?_
  rcases exists_between hc with ⟨d, hd, hdc⟩
  rcases exists_between hdc with ⟨e, hde, hec⟩
  have hnear : ∀ᶠ i in l, b i < e - d := (hclose δ hδ').eventually_lt_const
    (tsub_pos_of_lt hde)
  refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) hec
  filter_upwards [eventually_lt_of_limsup_lt (ha.trans_lt hd), hnear] with i hi hb
  calc
    (μ i).map (Y i) F ≤ a i + b i := hle i
    _ ≤ d + (e - d) := add_le_add hi.le hb.le
    _ = e := add_tsub_cancel_of_le hde.le

end KPZ
