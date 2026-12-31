module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Finite positive tests on a compact set (P2:L5396–5397). -/

public section

open Set Finset

namespace SigmaModel.EntropyHarmonic

/-- A nonnegative continuous base term and positive evaluations that jointly detect
every point of a compact set admit a uniform positive lower bound using finitely
many evaluations. -/
theorem finite_positive_tests {E I : Type*} [TopologicalSpace E] [Nonempty I]
    {K : Set E} (hK : IsCompact K) (B : E → ℝ) (T : I → E → ℝ)
    (hB : Continuous B) (hBn : ∀ x ∈ K, 0 ≤ B x) (hT : ∀ i, Continuous (T i))
    (hpos : ∀ x ∈ K, 0 < B x ∨ ∃ i, 0 < T i x) :
    ∃ (U : Finset I) (δ : ℝ), 0 < δ ∧
      ∀ x ∈ K, δ ≤ (∑ i ∈ U, max (T i x) 0) + B x := by
  classical
  let O (i : I) : Set E := {x | 0 < max (T i x) 0 + B x}
  have ho (i : I) : IsOpen (O i) :=
    isOpen_lt continuous_const (((hT i).max continuous_const).add hB)
  have hcover : K ⊆ ⋃ i, O i := by
    intro x hx
    rcases hpos x hx with hb | ⟨i, hi⟩
    · exact mem_iUnion.mpr ⟨Classical.arbitrary I,
        add_pos_of_nonneg_of_pos (le_max_right _ _) hb⟩
    · exact mem_iUnion.mpr ⟨i, add_pos_of_pos_of_nonneg (hi.trans_le (le_max_left _ _))
        (hBn x hx)⟩
  obtain ⟨U, hU⟩ := hK.elim_finite_subcover O ho hcover
  let F (x : E) := (∑ i ∈ U, max (T i x) 0) + B x
  have hF : Continuous F :=
    (continuous_finsetSum U fun i _ => (hT i).max continuous_const).add hB
  have hFp (x : E) (hx : x ∈ K) : 0 < F x := by
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hU hx)
    have hle : max (T i x) 0 ≤ ∑ j ∈ U, max (T j x) 0 :=
      single_le_sum (f := fun j => max (T j x) 0) (fun _ _ => le_max_right _ _) hi
    exact (show 0 < max (T i x) 0 + B x from hix).trans_le (add_le_add_left hle _)
  by_cases hk : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hk hF.continuousOn
    exact ⟨U, F x, hFp x hx, fun y hy => hmin hy⟩
  · exact ⟨U, 1, one_pos, fun x hx => (hk ⟨x, hx⟩).elim⟩

end SigmaModel.EntropyHarmonic
