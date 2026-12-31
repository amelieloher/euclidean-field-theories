module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A common modulus for sampled paths

The local sampling increment used in DelSampleJoin takes a real-valued modulus,
as in P2:L4507. Continuous derivative families on compact parameter sets admit
such a modulus.
-/

public section

namespace SigmaModel.DelSampleJoin

open Set Filter Metric
open scoped Topology

/-- Construct a modulus for a uniformly continuous map with bounded image. -/
theorem exists_modulus_of_uniformContinuousOn {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s : Set X} (hf : UniformContinuousOn f s)
    (hbounded : Bornology.IsBounded (f '' s)) :
    ∃ ω : ℝ → ℝ, (∀ r, 0 ≤ ω r) ∧ Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ ω (dist x y) := by
  let T (r : ℝ) := insert (0 : ℝ) {d | ∃ x ∈ s, ∃ y ∈ s, dist x y ≤ r ∧ d = dist (f x) (f y)}
  obtain ⟨M, hM⟩ := Metric.isBounded_iff.mp hbounded
  have hb (r : ℝ) : BddAbove (T r) := by
    refine ⟨max 0 M, ?_⟩
    rintro d (rfl | ⟨x, hx, y, hy, _, rfl⟩)
    · exact le_max_left _ _
    · exact (hM (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).trans (le_max_right _ _)
  have h0 (r : ℝ) : (0 : ℝ) ∈ T r := mem_insert _ _
  have hω (r : ℝ) : 0 ≤ sSup (T r) := le_csSup (hb r) (h0 r)
  refine ⟨fun r => sSup (T r), hω, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuousOn_iff.mp hf (ε / 2) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hω r)]
    refine (csSup_le (a := ε / 2) ⟨0, h0 r⟩ ?_).trans_lt (by linarith)
    rintro d (rfl | ⟨x, hx, y, hy, hxy, rfl⟩)
    · linarith
    · exact (hc x hx y hy (hxy.trans_lt ((le_abs_self r).trans_lt hr))).le
  · intro x hx y hy
    exact le_csSup (hb _) (Or.inr ⟨x, hx, y, hy, le_rfl, rfl⟩)

/-- Restrict a jointly continuous family to a compact product and take a common
modulus in the second variable. -/
theorem exists_spatial_modulus {P X E : Type*} [PseudoMetricSpace P]
    [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    {T : Set P} {S : Set X} {f : P × X → E} (hT : IsCompact T) (hS : IsCompact S)
    (hf : ContinuousOn f (T ×ˢ S)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ ω : ℝ → ℝ,
      (∀ r, 0 ≤ ω r) ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      (∀ p ∈ T, ∀ x ∈ S, ‖f (p, x)‖ ≤ B) ∧
      ∀ p ∈ T, ∀ q ∈ T, ∀ x ∈ S, ∀ y ∈ S,
        ‖f (p, x) - f (p, y)‖ + ‖f (q, x) - f (q, y)‖ ≤ ω (dist x y) := by
  have hc := hT.prod hS
  have hbc := (hc.image_of_continuousOn hf).isBounded
  obtain ⟨B, hB⟩ := (hc.image_of_continuousOn hf.norm).bddAbove
  obtain ⟨ω, hω, hω₀, hdist⟩ :=
    exists_modulus_of_uniformContinuousOn (hc.uniformContinuousOn_of_continuous hf) hbc
  refine ⟨max 1 B, le_max_left _ _, fun r => ω r + ω r, fun r => add_nonneg (hω r) (hω r),
    ?_, ?_, ?_⟩
  · simpa only [add_zero] using (hω₀.mono_left nhdsWithin_le_nhds).add
      (hω₀.mono_left nhdsWithin_le_nhds)
  · exact fun p hp x hx => (hB (mem_image_of_mem _ ⟨hp, hx⟩)).trans (le_max_right _ _)
  · intro p hp q hq x hx y hy
    have get (a : P) (ha : a ∈ T) :=
      hdist (a, x) ⟨ha, hx⟩ (a, y) ⟨ha, hy⟩
    have h₁ := get p hp
    have h₂ := get q hq
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)] at h₁ h₂
    rw [dist_eq_norm] at h₁ h₂
    exact add_le_add h₁ h₂

end SigmaModel.DelSampleJoin


