module

public import Phi44.Proofs.P1.Couple.Isometry
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! Isometric transfer from the real spectral span to the Gaussian span
and its action under translations, as in paper line 3356. -/

namespace Phi44.Proofs

open scoped InnerProductSpace

private theorem span_dense_in_closure {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → E) :
    let S := (Submodule.span ℝ (Set.range a)).topologicalClosure
    let a' (i : ι) : S := ⟨a i, Submodule.le_topologicalClosure _ (Submodule.subset_span
      (Set.mem_range_self i))⟩
    (Submodule.span ℝ (Set.range a')).topologicalClosure = ⊤ := by
  intro S a'
  apply top_unique
  intro x _
  change x ∈ closure (Submodule.span ℝ (Set.range a') : Set S)
  rw [closure_subtype]
  have hmap : (Submodule.span ℝ (Set.range a')).map S.subtype = Submodule.span ℝ (Set.range a) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  change (x : E) ∈ closure (((Submodule.span ℝ (Set.range a')).map S.subtype : Submodule ℝ E) : Set E)
  rw [hmap]
  exact x.property

/-- The matching Gram matrices determine an isometry between the closed
real spans of the spectral characters and the Gaussian coordinates. -/
public theorem coupling_closed_span_isometry {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (a : ι → E) (b : ι → F) (hGram : ∀ i j, ⟪a i, a j⟫_ℝ = ⟪b i, b j⟫_ℝ) :
    let S := (Submodule.span ℝ (Set.range a)).topologicalClosure
    let R := (Submodule.span ℝ (Set.range b)).topologicalClosure
    let a' (i : ι) : S := ⟨a i, Submodule.le_topologicalClosure _ (Submodule.subset_span
      (Set.mem_range_self i))⟩
    ∃ U : S →ₗᵢ[ℝ] R, ∀ i, (U (a' i) : F) = b i := by
  intro S R a'
  have : CompleteSpace R := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let b' (i : ι) : R := ⟨b i, Submodule.le_topologicalClosure _ (Submodule.subset_span
    (Set.mem_range_self i))⟩
  obtain ⟨U, hU⟩ := coupling_isometry_of_pairwise_inner a' b'
    (span_dense_in_closure a) (fun i j => hGram i j)
  exact ⟨U, fun i => congrArg Subtype.val (hU i)⟩

/-- Intertwining of the shift on the spectral and Gaussian spaces follows
by continuity once both shifts move each character or coordinate to the
one with the shifted index. -/
public theorem coupling_span_isometry_intertwines {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ι → E) (b : ι → F)
    (hDense : (Submodule.span ℝ (Set.range a)).topologicalClosure = ⊤)
    (U : E →ₗᵢ[ℝ] F) (hU : ∀ i, U (a i) = b i)
    (S : E →L[ℝ] E) (T : F →L[ℝ] F) (τ : ι → ι)
    (hS : ∀ i, S (a i) = a (τ i)) (hT : ∀ i, T (b i) = b (τ i)) :
    ∀ x, U (S x) = T (U x) := by
  let A := U.toContinuousLinearMap.comp S
  let B := T.comp U.toContinuousLinearMap
  have ha (i : ι) : A (a i) = B (a i) := by
    change U (S (a i)) = T (U (a i))
    rw [hS, hU, hU, hT]
  have hc : ∀ x ∈ Submodule.span ℝ (Set.range a), A x = B x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ha i
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul r x _ hx => rw [map_smul, map_smul, hx]
  intro x
  have hx : x ∈ (Submodule.span ℝ (Set.range a)).topologicalClosure := by
    rw [hDense]
    exact Submodule.mem_top
  exact closure_minimal hc (isClosed_eq A.continuous B.continuous) hx

end Phi44.Proofs
