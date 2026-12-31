module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Measurable selection from a countable reference family, P2:L4598–4602. -/

public section

namespace SigmaModel.ProbPath

/-- Select a reference point within a given distance whenever such a point exists. -/
theorem measurable_near_index {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (r : ℕ → X) (δ : ℝ) :
    ∃ i : X → ℕ, Measurable i ∧
      ∀ x, (∃ k, dist x (r k) < δ) → dist x (r (i x)) < δ := by
  classical
  let S (k : ℕ) : Set X := Metric.ball (r k) δ
  let U := ⋃ k, S k
  have hm (k : ℕ) : MeasurableSet (S k) := Metric.isOpen_ball.measurableSet
  have hU : MeasurableSet U := MeasurableSet.iUnion hm
  let p (x : X) (k : ℕ) : Prop := x ∈ S k ∨ x ∉ U
  have hp (x : X) : ∃ k, p x k := by
    by_cases hx : x ∈ U
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr hx⟩
  have hmeas (k : ℕ) : MeasurableSet {x | p x k} := (hm k).union hU.compl
  let i (x : X) := Nat.find (hp x)
  refine ⟨i, measurable_find hp hmeas, ?_⟩
  intro x hx
  have hxu : x ∈ U := by
    obtain ⟨k,hk⟩ := hx
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  exact (Nat.find_spec (hp x)).resolve_right (not_not_intro hxu)

end SigmaModel.ProbPath
