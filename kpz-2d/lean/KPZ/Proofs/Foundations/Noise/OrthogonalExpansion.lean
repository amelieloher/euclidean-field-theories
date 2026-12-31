module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! # Orthogonal expansions allowing zero entries

Removing the zeros gives the ordinary orthonormal system. Gram–Schmidt on a dense
sequence supplies such a system even in finite-dimensional or trivial spaces.
-/

public section

open scoped InnerProductSpace
open TopologicalSpace InnerProductSpace

namespace KPZ.Foundations.Noise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {e : ℕ → H}

theorem orthogonal_of_orthonormal_nonzero
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i)) :
    Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0 := by
  intro i j hij
  by_cases hi : e i = 0
  · rw [hi, inner_zero_left]
  by_cases hj : e j = 0
  · rw [hj, inner_zero_right]
  exact he.inner_eq_zero (show (⟨i, hi⟩ : {k | e k ≠ 0}) ≠ ⟨j, hj⟩ from
    fun h => hij (congrArg Subtype.val h))

private theorem support_inner_smul (e : ℕ → H) (h : H) :
    Function.support (fun i => ⟪e i, h⟫_ℝ • e i) ⊆ {i | e i ≠ 0} := by
  intro i hi
  contrapose! hi
  have hzero : e i = 0 := by simpa only [Set.mem_ofPred_eq, not_not] using hi
  simp [hzero]

variable [CompleteSpace H]

/-- Partial vector expansions along an orthonormal system with zeros are summable. -/
theorem summable_inner_smul
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i)) (h : H) :
    Summable fun i => ⟪e i, h⟫_ℝ • e i := by
  have hs := (he.orthogonalFamily.summable_iff_norm_sq_summable
    (fun i => ⟪e i, h⟫_ℝ)).2 (he.inner_products_summable h)
  obtain ⟨x, hx⟩ := hs
  exact ((hasSum_subtype_iff_of_support_subset (support_inner_smul e h)).1 hx).summable

/-- A dense system with zeros gives the full Hilbert expansion. -/
theorem hasSum_inner_smul_of_dense
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤) (h : H) :
    HasSum (fun i => ⟪e i, h⟫_ℝ • e i) h := by
  have hs : Submodule.span ℝ (Set.range (fun i : {i | e i ≠ 0} => e i)) =
      Submodule.span ℝ (Set.range e) := by
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
    · apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      by_cases hi : e i = 0
      · rw [hi]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hd' : ⊤ ≤ (Submodule.span ℝ (Set.range (fun i : {i | e i ≠ 0} => e i))).topologicalClosure :=
    (congrArg Submodule.topologicalClosure hs |>.trans hd).ge
  let b := HilbertBasis.mk he hd'
  have hb : ⇑b = fun i : {i | e i ≠ 0} => e i := HilbertBasis.coe_mk he hd'
  apply (hasSum_subtype_iff_of_support_subset (support_inner_smul e h)).1
  change HasSum (fun i : {i | e i ≠ 0} => ⟪e i, h⟫_ℝ • e i) h
  simpa only [b.repr_apply_apply, hb] using b.hasSum_repr h

omit [CompleteSpace H] in
/-- A separable Hilbert space admits a countable dense orthogonal system with
each nonzero vector normalized. -/
theorem exists_dense_orthonormal_nonzero [SeparableSpace H] :
    ∃ e : ℕ → H, Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i) ∧
      (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤ := by
  let d := denseSeq H
  use gramSchmidtNormed ℝ d, gramSchmidtNormed_orthonormal' d
  rw [span_gramSchmidtNormed_range, span_gramSchmidt, eq_top_iff]
  intro x _
  exact closure_mono Submodule.subset_span (denseRange_denseSeq H x)

end KPZ.Foundations.Noise
