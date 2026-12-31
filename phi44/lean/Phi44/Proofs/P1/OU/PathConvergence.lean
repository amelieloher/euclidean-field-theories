module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# From finite-dimensional marginals to convergence of continuous paths

This is the compactness and uniqueness argument at the end of Theorem D
(paper line 5007).
-/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Phi44.Proofs

private theorem ou_continuous_restrict {E : Type*} [TopologicalSpace E]
    (I : Finset ℝ≥0) : Continuous (fun p : C(ℝ≥0, E) => fun t : I => p t) :=
  continuous_pi fun _ => continuous_eval_const _

private theorem ou_eq_of_finiteMarginals {n : ℕ}
    (μ ν : ProbabilityMeasure C(ℝ≥0, Fin n → ℝ))
    (h : ∀ I : Finset ℝ≥0, μ.map (fun p => fun t : I => p t) = ν.map (fun p => fun t : I => p t)) :
    μ = ν := by
  let e (p : C(ℝ≥0, Fin n → ℝ)) : ℝ≥0 → Fin n → ℝ := p
  have he : Measurable e := Measurable.of_eval ContinuousMap.measurable_eval
  let marg (I : Finset ℝ≥0) : Measure (I → Fin n → ℝ) :=
    ((ν.map (fun p => fun t : I => p t)) : Measure _)
  have (I : Finset ℝ≥0) : IsFiniteMeasure (marg I) := by
    dsimp [marg]
    infer_instance
  have hr (I : Finset ℝ≥0) : Measurable (I.restrict (π := fun _ => Fin n → ℝ)) :=
    Measurable.of_eval fun t => measurable_pi_apply (t : ℝ≥0)
  have hμ : IsProjectiveLimit ((μ : Measure _).map e) marg := by
    intro I
    rw [Measure.map_map (hr I) he]
    exact congrArg ProbabilityMeasure.toMeasure (h I)
  have hν : IsProjectiveLimit ((ν : Measure _).map e) marg := by
    intro I
    rw [Measure.map_map (hr I) he]
    rfl
  have hMaps := hμ.unique hν
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  have hc : (inferInstance : MeasurableSpace C(ℝ≥0, Fin n → ℝ)) =
      (inferInstance : MeasurableSpace (ℝ≥0 → Fin n → ℝ)).comap e := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, e]
    rfl
  have hs' : @MeasurableSet _ ((inferInstance : MeasurableSpace (ℝ≥0 → Fin n → ℝ)).comap e) s :=
    hc ▸ hs
  obtain ⟨A, hA, rfl⟩ := hs'
  rw [← Measure.map_apply he hA, hMaps, Measure.map_apply he hA]

/-- Tightness and weak convergence of all finite time marginals imply weak
convergence in the compact-open path space. -/
public theorem ou_tendsto_of_tight_finiteMarginals
    {ι : Type*} {l : Filter ι} {n : ℕ}
    (μs : ι → ProbabilityMeasure C(ℝ≥0, Fin n → ℝ))
    (μ : ProbabilityMeasure C(ℝ≥0, Fin n → ℝ))
    (hTight : IsTightMeasureSet (ProbabilityMeasure.toMeasure '' range μs))
    (hMarg : ∀ I : Finset ℝ≥0,
      Tendsto (fun i => (μs i).map (fun p => fun t : I => p t)) l
        (𝓝 (μ.map (fun p => fun t : I => p t)))) :
    Tendsto μs l (𝓝 μ) := by
  apply (isCompact_closure_of_isTightMeasureSet hTight).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun i => subset_closure (mem_range_self i))
  intro ν _ hν
  apply ou_eq_of_finiteMarginals ν μ
  intro I
  have hc := (ProbabilityMeasure.continuous_map (ou_continuous_restrict (E := Fin n → ℝ) I)).continuousAt (x := ν)
  have hCluster := hν.continuousAt_comp hc
  exact eq_of_nhds_neBot ((hCluster.clusterPt).mono (hMarg I))

end Phi44.Proofs
