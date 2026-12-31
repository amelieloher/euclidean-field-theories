module

public import Phi44.Defs.P1b.Dynamics
import Phi44.Proofs.P1.OU.SchwartzCompleteness
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Evaluation along weakly continuous distribution paths

On a compact time set, Banach–Steinhaus supplies the uniformity in
the Schwartz test argument needed to test the weak equation along a
path of tests.
-/

open Filter Topology
open scoped SchwartzMap

namespace Phi44.Proofs

/-- A weakly continuous compactly indexed family of tempered distributions
is uniformly equicontinuous in its Schwartz argument. -/
public theorem ou_distribution_uniformEquicontinuous
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (D : T → RealDistribution) (hD : ∀ f, Continuous (fun t => D t f)) :
    UniformEquicontinuous (fun t f => D t f) := by
  let _ : CompleteSpace SchwartzTestFn := ou_schwartz_complete
  let _ : FirstCountableTopology SchwartzTestFn :=
    (schwartz_withSeminorms ℝ Space ℝ).firstCountableTopology
  let _ : (uniformity SchwartzTestFn).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  refine (norm_withSeminorms ℝ ℝ).banach_steinhaus (𝓕 := D) fun _ f => ?_
  exact (isCompact_range (continuous_norm.comp (hD f))).bddAbove

/-- Joint evaluation is continuous on a compact time set for a weakly
continuous tempered distribution path. -/
public theorem ou_distribution_evaluation_continuous
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (D : T → RealDistribution) (hD : ∀ f, Continuous (fun t => D t f)) :
    Continuous (fun z : T × SchwartzTestFn => D z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hEq := (ou_distribution_uniformEquicontinuous D hD).equicontinuous z.2
  have h₁ := Metric.equicontinuousAt_iff_right.mp hEq (ε / 2) (by positivity)
  have h₂ := Metric.tendsto_nhds.mp ((hD z.2).continuousAt (x := z.1)) (ε / 2) (by positivity)
  filter_upwards [continuous_snd.continuousAt (x := z) h₁, continuous_fst.continuousAt (x := z) h₂]
    with y hy₁ hy₂
  apply (dist_triangle (D y.1 y.2) (D y.1 z.2) (D z.1 z.2)).trans_lt
  rw [dist_comm (D y.1 y.2)]
  exact (add_lt_add (hy₁ y.1) hy₂).trans_eq (add_halves ε)

end Phi44.Proofs
