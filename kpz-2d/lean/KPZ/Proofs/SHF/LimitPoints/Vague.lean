module

public import KPZ.Proofs.Foundations.RandomMeasure.GeneralPolish
public import KPZ.Defs.Plane
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The vague metric on the locally finite measures of `ℝ² × ℝ²`

The state space of the extraction (`Foundations.finiteListLimits`) for the existence of limit
points: `PlanePairRadonMeasure` with the countable-test metric of the RM port, which induces the
vague topology and is complete (`pairMetric`, `pairMetric_complete`). The metric is bounded by
finitely many test pairings plus a small tail (`dist_le_sum_add_tail`, `exists_tail_le`).
-/

open MeasureTheory Filter Topology Set Encodable
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.LimitPointsProof

open KPZ.RandomMeasure

/-- The compact exhaustion of `ℝ² × ℝ²` used for the tests. -/
@[expose] public noncomputable def pairExhaustion : CompactExhaustion (Plane × Plane) :=
  vagueCompactExhaustion (Plane × Plane)

/-- The countable tests. -/
@[expose] public noncomputable def pairTest (m : (ℕ × ℕ) ⊕ ℕ) : C_c(Plane × Plane, ℝ) :=
  countableVagueTest pairExhaustion m

/-- The countable-test metric with the vague topology. -/
@[expose, instance_reducible] public noncomputable def pairMetric :
    MetricSpace PlanePairRadonMeasure :=
  MetricSpace.replaceTopology (vagueMetricSpace pairExhaustion)
    (vagueMetricTopology_eq_vagueTopology pairExhaustion).symm

/-- The metric is complete. -/
public theorem pairMetric_complete : @CompleteSpace PlanePairRadonMeasure
    pairMetric.toUniformSpace := by
  have h := vagueMetric_complete pairExhaustion
  unfold pairMetric
  rwa [MetricSpace.replaceTopology_eq]

/-- The metric as a series of the test pairings. -/
public theorem pairMetric_dist (μ ν : PlanePairRadonMeasure) :
    @dist _ pairMetric.toDist μ ν = ∑' m, min ((2⁻¹ : ℝ) ^ encode m)
      |vaguePairing μ (pairTest m) - vaguePairing ν (pairTest m)| := by
  have h := dist_countableVagueReadout pairExhaustion μ ν
  simp only at h
  change @dist _ (vagueMetricSpace pairExhaustion).toDist μ ν = _
  rw [← h]
  exact PiCountable.dist_eq_tsum _ _

/-- **The metric is bounded by finitely many test pairings plus the tail.** -/
public theorem dist_le_sum_add_tail (μ ν : PlanePairRadonMeasure) (F : Finset ((ℕ × ℕ) ⊕ ℕ)) :
    @dist _ pairMetric.toDist μ ν ≤ ∑ m ∈ F, min 1
      |vaguePairing μ (pairTest m) - vaguePairing ν (pairTest m)| +
        ∑' m : {m // m ∉ F}, (2⁻¹ : ℝ) ^ encode (m : (ℕ × ℕ) ⊕ ℕ) := by
  set d : (ℕ × ℕ) ⊕ ℕ → ℝ := fun m => min ((2⁻¹ : ℝ) ^ encode m)
    |vaguePairing μ (pairTest m) - vaguePairing ν (pairTest m)| with hd
  have hc : Summable fun m : (ℕ × ℕ) ⊕ ℕ => (2⁻¹ : ℝ) ^ encode m := by
    simpa [one_div] using summable_geometric_two_encode
  have hs : Summable d :=
    .of_nonneg_of_le (fun m => le_min (by positivity) (abs_nonneg _)) (fun m => min_le_left _ _) hc
  rw [pairMetric_dist, ← hs.sum_add_tsum_compl (s := F)]
  refine add_le_add (Finset.sum_le_sum fun m _ => ?_) ?_
  · exact min_le_min_right _ (pow_le_one₀ (by norm_num) (by norm_num))
  · exact (hs.subtype _).tsum_le_tsum (fun m => min_le_left _ _) (hc.subtype _)

/-- **The tail of the weights is small** outside a finite set. -/
public theorem exists_tail_le {ε : ℝ} (hε : 0 < ε) : ∃ F : Finset ((ℕ × ℕ) ⊕ ℕ),
    ∑' m : {m // m ∉ F}, (2⁻¹ : ℝ) ^ encode (m : (ℕ × ℕ) ⊕ ℕ) ≤ ε := by
  have h := tendsto_tsum_compl_atTop_zero fun m : (ℕ × ℕ) ⊕ ℕ => (2⁻¹ : ℝ) ^ encode m
  obtain ⟨F, hF⟩ := (h.eventually (Iic_mem_nhds hε)).exists
  exact ⟨F, hF⟩

end KPZ.SHF.LimitPointsProof
