module

public import KPZ.Proofs.Sec11.Derivative.Slutsky
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Finite lists of real perturbations in a joint limit -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ

/-- Replace finitely many real coordinates of a joint distributional limit when
each coordinate error tends to zero in probability on its own probability space. -/
public theorem tendstoInDistribution_replace_finite_coordinates
    {ι α Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    [MeasurableSpace Ω'] [TopologicalSpace α] [PseudoMetrizableSpace α]
    [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {j : ℕ}
    {X : ∀ i, Ω i → α} {Y V : ∀ i, Ω i → Fin j → ℝ} {Z : Ω' → α × (Fin j → ℝ)}
    (hX : TendstoInDistribution (fun i ω => (X i ω, V i ω)) l Z μ ν)
    (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hclose : ∀ q δ, 0 < δ →
      Tendsto (fun i => μ i {ω | δ < |Y i ω q - V i ω q|}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω => (X i ω, Y i ω)) l Z μ ν := by
  let : PseudoMetricSpace α := pseudoMetrizableSpacePseudoMetric α
  have hm (i : ι) : AEMeasurable (fun ω => (X i ω, Y i ω)) (μ i) :=
    (hX.forall_aemeasurable i).fst.prodMk (hY i)
  apply tendstoInDistribution_of_dist_varying hX hm
  intro δ hδ
  let E (i : ι) (q : Fin j) := {ω | δ < |Y i ω q - V i ω q|}
  have hsum : Tendsto (fun i => ∑ q, μ i (E i q)) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun q _ => hclose q δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) fun i => ?_
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ (E i))
  intro ω hω
  by_contra hn
  have hle : dist (Y i ω) (V i ω) ≤ δ := (dist_pi_le_iff hδ.le).2 fun q => by
    rw [Real.dist_eq]
    exact le_of_not_gt (fun h => hn (mem_iUnion.2 ⟨q, h⟩))
  exact (not_lt_of_ge (max_le (by simpa only [dist_self] using hδ.le) hle)) hω

end KPZ
