module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Finite approximation of an equicontinuous family

This gives the finite collection of path endpoints in DelSampleJoin, P2:L4491–4507
and P2:L4517–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Set Metric

/-- Uniformly equicontinuous families with totally bounded domain and common range
have finite uniform nets consisting of members of the family. -/
theorem finite_uniform_net {I X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : I → X → Y) (hX : TotallyBounded (univ : Set X)) {s : Set Y} (hY : TotallyBounded s)
    (hrange : ∀ i x, f i x ∈ s)
    (hcont : ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ i x y, dist x y < δ → dist (f i x) (f i y) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set I, t.Finite ∧ ∀ i, ∃ j ∈ t, ∀ x, dist (f i x) (f j x) < ε := by
  classical
  by_cases hI : Nonempty I
  · let : Nonempty I := hI
    obtain ⟨δ, hδ, hsmall⟩ := hcont (ε / 4) (by positivity)
    obtain ⟨S, hS, hcover⟩ := Metric.totallyBounded_iff.mp hX δ hδ
    obtain ⟨T, hT, hTcover⟩ := Metric.totallyBounded_iff.mp hY (ε / 4) (by positivity)
    let : Finite S := hS.to_subtype
    let : Finite T := hT.to_subtype
    have hnear (i : I) (x : S) : ∃ y : T, dist (f i x) y < ε / 4 := by
      obtain ⟨y, hy, hdy⟩ := mem_iUnion₂.mp (hTcover (hrange i x))
      exact ⟨⟨y, hy⟩, hdy⟩
    choose code hcode using hnear
    let rep := Function.invFun code
    refine ⟨range rep, finite_range _, fun i => ?_⟩
    let j := rep (code i)
    have hj : code j = code i := Function.invFun_eq ⟨i, rfl⟩
    refine ⟨j, mem_range_self _, fun x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    let y' : S := ⟨y, hy⟩
    have hy' : dist x (y' : X) < δ := hxy
    have heq : code j y' = code i y' := congrFun hj y'
    have hd := dist_triangle_right (f i y') (f j y') (code i y' : Y)
    have hdi := hcode i y'
    have hdj := hcode j y'
    rw [heq] at hdj
    have hmid : dist (f i y') (f j y') < ε / 2 := by linarith
    have hsum := dist_triangle4_right (f i x) (f j x) (f i y') (f j y')
    linarith [hsmall i x y' hy', hsmall j x y' hy']
  · exact ⟨∅, finite_empty, fun i => (hI ⟨i⟩).elim⟩

end SigmaModel.DelSampleJoin

