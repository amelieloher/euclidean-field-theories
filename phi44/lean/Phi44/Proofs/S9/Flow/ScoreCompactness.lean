module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Compactness of anchored scores in Proposition 9.5

The pointwise compactness argument uses restriction to a countable dense set.
Equicontinuity upgrades the subsequential convergence to uniform convergence
on every compact subset (paper line 2938).
-/

open Filter Set TopologicalSpace
open scoped NNReal Topology

namespace Phi44.Proofs

private theorem scoreUniformOnCompacts {X : Type*} [MetricSpace X]
    {l : Filter ℕ} {K : ℝ≥0} {F : ℕ → X → ℝ} {f : X → ℝ}
    (hF : ∀ n, LipschitzWith K (F n)) (ht : Tendsto F l (𝓝 f))
    {s : Set X} (hs : IsCompact s) : TendstoUniformlyOn F f l s := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  rw [tendstoUniformlyOn_iff_restrict]
  have he : Equicontinuous (fun n (x : s) => F n x) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let D : ℝ := ↑K + 1
    have hD : 0 < D := by positivity
    refine ⟨ε / D, div_pos hε hD, fun y hy n => ?_⟩
    calc
      dist (F n x) (F n y) ≤ (K : ℝ) * dist (x : X) (y : X) := (hF n).dist_le_mul _ _
      _ ≤ D * dist y x := by
        rw [dist_comm y x]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < ε := (lt_div_iff₀' hD).mp hy
  have hh := (he.tendsto_uniformFun_iff_pi l (fun x => f x)).2
    ((continuous_pi fun x : s => continuous_apply (x : X)).continuousAt.tendsto.comp ht)
  exact UniformFun.tendsto_iff_tendstoUniformly.mp hh

/-- Every sequence of functions with a common Lipschitz constant and a common zero
has a subsequence converging uniformly on compact sets of a separable metric space. -/
public theorem criticalFlow_scoreSubsequence {X : Type*} [MetricSpace X] [SeparableSpace X]
    (o : X) {K : ℝ≥0} {F : ℕ → X → ℝ}
    (hF : ∀ n, LipschitzWith K (F n)) (hzero : ∀ n, F n o = 0) :
    ∃ f : X → ℝ, LipschitzWith K f ∧ f o = 0 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ s : Set X, IsCompact s → TendstoUniformlyOn (F ∘ φ) f atTop s := by
  let : Nonempty X := ⟨o⟩
  obtain ⟨e, he⟩ := exists_dense_seq X
  let S : Set (X → ℝ) := {f | LipschitzWith K f ∧ f o = 0}
  have hclosed : IsClosed S :=
    (isClosed_setOfPred_lipschitzWith K).inter (isClosed_eq (continuous_apply o) continuous_const)
  have hcompact : IsCompact S := by
    have hb (x : X) : IsCompact (Icc (-(K : ℝ) * dist x o) ((K : ℝ) * dist x o)) := isCompact_Icc
    refine (isCompact_univ_pi hb).of_isClosed_subset hclosed ?_
    intro f hf x _
    have hl := hf.1.dist_le_mul x o
    rw [hf.2, Real.dist_eq, sub_zero, abs_le] at hl
    exact ⟨by simpa only [neg_mul] using hl.1, hl.2⟩
  let R (f : X → ℝ) (n : ℕ) := f (e n)
  have hR : Continuous R := continuous_pi fun n => continuous_apply (e n)
  have hRF : ∀ n, (R ∘ F) n ∈ R '' S := fun n => ⟨F n, ⟨hF n, hzero n⟩, rfl⟩
  obtain ⟨_, ⟨f, hf, rfl⟩, φ, hφ, hlim⟩ := (hcompact.image hR).tendsto_subseq hRF
  have ht : Tendsto (F ∘ φ) atTop (𝓝 f) := by
    refine hcompact.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun n => ⟨hF _, hzero _⟩) ?_
    intro g hg hg'
    have hRg := hg'.continuousAt_comp hR.continuousAt
    obtain ⟨ψ, hψ, hψlim⟩ := hRg.tendsto_subseq
    have hEq : R g = R f := tendsto_nhds_unique hψlim (hlim.comp hψ.tendsto_atTop)
    refine Continuous.ext_on he hg.1.continuous hf.1.continuous ?_
    rintro _ ⟨n, rfl⟩
    exact congrFun hEq n
  exact ⟨f, hf.1, hf.2, φ, hφ, fun _ hs => scoreUniformOnCompacts (fun n => hF (φ n)) ht hs⟩

end Phi44.Proofs
