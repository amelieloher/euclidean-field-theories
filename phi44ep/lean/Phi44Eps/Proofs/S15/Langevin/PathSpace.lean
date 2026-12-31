module

public import Phi44Eps.Defs.Lattice
public import Phi44Eps.Defs.P1b.Process
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Laws on the space of paths

* `pathLaw_stationary`, `pathLaw_reversible`: stationarity and reversibility (`paper/phi44eps.tex`, line 364) are properties of the law of the paths, and they pass
  to weak limits (`stationary_of_tendsto`, `reversible_of_tendsto`; line 5709, "It is stationary and reversible, since every `φ_j` is").
* `tendsto_of_uniform`, `exists_modulus`: weak convergence on `C([0,∞), ℝ^{ℤ³})` is tested with uniformly continuous functions, and such a function is almost constant on the pairs of
  paths which are close at finitely many sites on a bounded time interval.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology Uniformity

namespace Phi44Eps.Proofs.TorusLimit

section Laws

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {φ : ℝ≥0 → Ω → E} {Q : Measure C(ℝ≥0, E)}

private theorem measurable_values {n : ℕ} (t : Fin n → ℝ≥0) : Measurable fun (u : C(ℝ≥0, E)) i => u (t i) :=
  Measurable.of_eval fun i => ContinuousMap.measurable_eval (t i)

private theorem pathLaw_aemeasurable (h : HasPathLaw φ P Q) (t : ℝ≥0) : AEMeasurable (φ t) P := by
  obtain ⟨Z, hZ, hφ⟩ := h
  exact ((ContinuousMap.measurable_eval t).comp_aemeasurable hZ.aemeasurable).congr (by filter_upwards [hφ] with ω hω using hω t)

private theorem pathLaw_map_values (h : HasPathLaw φ P Q) {n : ℕ} (t : Fin n → ℝ≥0) : P.map (fun ω i => φ (t i) ω) = Q.map fun u i => u (t i) := by
  obtain ⟨Z, hZ, hφ⟩ := h
  rw [← hZ.map_eq, AEMeasurable.map_map_of_aemeasurable (measurable_values t).aemeasurable hZ.aemeasurable]
  exact Measure.map_congr (by filter_upwards [hφ] with ω hω using funext fun i => (hω (t i)).symm)

theorem pathLaw_stationary (h : HasPathLaw φ P Q) : IsStationaryProcess φ P ↔ IsStationaryProcess (fun t (u : C(ℝ≥0, E)) => u t) Q := by
  refine ⟨fun H => ⟨fun t => (ContinuousMap.measurable_eval t).aemeasurable, fun s n t => ?_⟩, fun H => ⟨pathLaw_aemeasurable h, fun s n t => ?_⟩⟩
  · rw [← pathLaw_map_values h, ← pathLaw_map_values h, H.map_shift]
  · rw [pathLaw_map_values h t, pathLaw_map_values h fun i => t i + s, H.map_shift]

theorem pathLaw_reversible (h : HasPathLaw φ P Q) : IsReversibleProcess φ P ↔ IsReversibleProcess (fun t (u : C(ℝ≥0, E)) => u t) Q := by
  refine ⟨fun H => ⟨fun t => (ContinuousMap.measurable_eval t).aemeasurable, fun T n t ht => ?_⟩, fun H => ⟨pathLaw_aemeasurable h, fun T n t ht => ?_⟩⟩
  · rw [← pathLaw_map_values h, ← pathLaw_map_values h, H.map_reverse T n t ht]
  · rw [pathLaw_map_values h t, pathLaw_map_values h fun i => T - t i, H.map_reverse T n t ht]

omit [TopologicalSpace E] [BorelSpace E] in
private theorem map_comp_values {F : Type*} [MeasurableSpace F] {π : E → F} (hπ : Measurable π) (hφ : ∀ t, AEMeasurable (φ t) P) {n : ℕ} (t : Fin n → ℝ≥0) :
    P.map (fun ω i => π (φ (t i) ω)) = (P.map fun ω i => φ (t i) ω).map fun z i => π (z i) := by
  have h : Measurable fun (z : Fin n → E) i => π (z i) := Measurable.of_eval fun i => hπ.comp (measurable_pi_apply i)
  rw [AEMeasurable.map_map_of_aemeasurable h.aemeasurable (AEMeasurable.of_eval fun i => hφ (t i))]
  rfl

omit [TopologicalSpace E] [BorelSpace E] in
/-- A function of a stationary process is stationary. -/
theorem stationary_comp {F : Type*} [MeasurableSpace F] {π : E → F} (hπ : Measurable π) (h : IsStationaryProcess φ P) :
    IsStationaryProcess (fun t ω => π (φ t ω)) P :=
  ⟨fun t => hπ.comp_aemeasurable (h.aemeasurable t), fun s n t => by
    rw [map_comp_values hπ h.aemeasurable t, map_comp_values hπ h.aemeasurable fun i => t i + s, h.map_shift]⟩

omit [TopologicalSpace E] [BorelSpace E] in
/-- A function of a reversible process is reversible. -/
theorem reversible_comp {F : Type*} [MeasurableSpace F] {π : E → F} (hπ : Measurable π) (h : IsReversibleProcess φ P) :
    IsReversibleProcess (fun t ω => π (φ t ω)) P :=
  ⟨fun t => hπ.comp_aemeasurable (h.aemeasurable t), fun T n t ht => by
    rw [map_comp_values hπ h.aemeasurable t, map_comp_values hπ h.aemeasurable fun i => T - t i, h.map_reverse T n t ht]⟩

omit [TopologicalSpace E] [BorelSpace E] in
/-- All values of a stationary process have the same law. -/
theorem stationary_map_eq (h : IsStationaryProcess φ P) (t : ℝ≥0) : P.map (φ t) = P.map (φ 0) := by
  have h1 := congrArg (Measure.map fun z : Fin 1 → E => z 0) (h.map_shift t 1 fun _ => 0)
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable (AEMeasurable.of_eval fun i => h.aemeasurable _),
    AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable (AEMeasurable.of_eval fun i => h.aemeasurable _)] at h1
  simpa only [Function.comp_def, zero_add] using h1

end Laws

/-! ### Limits -/

section Limits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {Qs : ι → ProbabilityMeasure C(ℝ≥0, Field)} {Q : ProbabilityMeasure C(ℝ≥0, Field)}

private theorem map_values_eq (h : Tendsto Qs l (𝓝 Q)) {n : ℕ} {s t : Fin n → ℝ≥0}
    (hs : ∀ i, (Qs i : Measure C(ℝ≥0, Field)).map (fun u j => u (s j)) = (Qs i : Measure C(ℝ≥0, Field)).map fun u j => u (t j)) :
    (Q : Measure C(ℝ≥0, Field)).map (fun u j => u (s j)) = (Q : Measure C(ℝ≥0, Field)).map fun u j => u (t j) := by
  have hc : ∀ t : Fin n → ℝ≥0, Continuous fun (u : C(ℝ≥0, Field)) j => u (t j) := fun t => continuous_pi fun j => continuous_eval_const (t j)
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Qs Q h (hc s)
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Qs Q h (hc t)
  have h3 : (fun i => (Qs i).map fun u j => u (s j)) = fun i => (Qs i).map fun u j => u (t j) := funext fun i => Subtype.ext (hs i)
  rw [h3] at h1
  have h4 : Q.map (fun u j => u (s j)) = Q.map fun u j => u (t j) := tendsto_nhds_unique h1 h2
  exact congrArg ProbabilityMeasure.toMeasure h4

theorem stationary_of_tendsto (h : Tendsto Qs l (𝓝 Q)) (hs : ∀ i, IsStationaryProcess (fun t (u : C(ℝ≥0, Field)) => u t) (Qs i : Measure C(ℝ≥0, Field))) :
    IsStationaryProcess (fun t (u : C(ℝ≥0, Field)) => u t) (Q : Measure C(ℝ≥0, Field)) :=
  ⟨fun t => (ContinuousMap.measurable_eval t).aemeasurable, fun s n t => map_values_eq h fun i => (hs i).map_shift s n t⟩

theorem reversible_of_tendsto (h : Tendsto Qs l (𝓝 Q)) (hs : ∀ i, IsReversibleProcess (fun t (u : C(ℝ≥0, Field)) => u t) (Qs i : Measure C(ℝ≥0, Field))) :
    IsReversibleProcess (fun t (u : C(ℝ≥0, Field)) => u t) (Q : Measure C(ℝ≥0, Field)) :=
  ⟨fun t => (ContinuousMap.measurable_eval t).aemeasurable, fun T n t ht => map_values_eq h fun i => (hs i).map_reverse T n t ht⟩

omit [l.NeBot] in
/-- Weak convergence is tested with bounded uniformly continuous functions. -/
theorem tendsto_of_uniform [l.IsCountablyGenerated]
    (h : ∀ F : C(ℝ≥0, Field) → ℝ, UniformContinuous F → (∃ M, ∀ u, |F u| ≤ M) →
      Tendsto (fun i => ∫ u, F u ∂(Qs i : Measure C(ℝ≥0, Field))) l (𝓝 (∫ u, F u ∂(Q : Measure C(ℝ≥0, Field))))) : Tendsto Qs l (𝓝 Q) := by
  let instPathMetric : PseudoMetricSpace C(ℝ≥0, Field) := UniformSpace.pseudoMetricSpace C(ℝ≥0, Field)
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun F ⟨M, hM⟩ ⟨L, hL⟩ => h F hL.uniformContinuous ⟨|F 0| + M, fun u => ?_⟩
  have h1 := hM u 0
  rw [Real.dist_eq] at h1
  linarith only [h1, abs_sub_abs_le_abs_sub (F u) (F 0)]

end Limits

/-- A uniformly continuous function of the path is almost constant on pairs of paths that are close at finitely many sites on a bounded time interval. -/
theorem exists_modulus {F : C(ℝ≥0, Field) → ℝ} (hF : UniformContinuous F) {η : ℝ} (hη : 0 < η) :
    ∃ (T : ℝ≥0) (s : Finset Site) (d : ℝ), 0 < d ∧ ∀ u v : C(ℝ≥0, Field), (∀ t ≤ T, ∀ x ∈ s, |u t x - v t x| < d) → |F u - F v| < η := by
  classical
  have h1 : {p : C(ℝ≥0, Field) × C(ℝ≥0, Field) | dist (F p.1) (F p.2) < η} ∈ 𝓤 C(ℝ≥0, Field) := hF (Metric.dist_mem_uniformity hη)
  obtain ⟨K, V, hK, hV, hKV⟩ := (ContinuousMap.mem_compactConvergence_entourage_iff _).1 h1
  rw [Pi.uniformity, Filter.mem_iInf] at hV
  obtain ⟨I, hI, U, hU, rfl⟩ := hV
  have h2 : ∀ i : I, ∃ d > 0, ∀ a b : Field, |a i - b i| < d → (a, b) ∈ U i := fun i => by
    obtain ⟨A, hA, hAU⟩ := Filter.mem_comap.1 (hU i)
    obtain ⟨d, hd, hdA⟩ := Metric.mem_uniformity_dist.1 hA
    exact ⟨d, hd, fun a b hab => hAU (hdA (by rwa [Real.dist_eq]))⟩
  choose d hd hdU using h2
  have hfin : Finite I := hI
  have instIndexFintype : Fintype I := Fintype.ofFinite I
  obtain ⟨T, hT⟩ := hK.bddAbove
  obtain ⟨d₀, hd₀, hle⟩ : ∃ d₀ > 0, ∀ i, d₀ ≤ d i := by
    rcases isEmpty_or_nonempty I with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min d
      exact ⟨d i, hd i, hi⟩
  refine ⟨T, hI.toFinset, d₀, hd₀, fun u v huv => ?_⟩
  have h3 := @hKV (u, v) fun t ht => mem_iInter.2 fun i => hdU i _ _ ((huv t (hT ht) i (hI.mem_toFinset.2 i.2)).trans_le (hle i))
  rwa [← Real.dist_eq]

end Phi44Eps.Proofs.TorusLimit
