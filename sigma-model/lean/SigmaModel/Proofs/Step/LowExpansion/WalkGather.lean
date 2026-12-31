module

public import SigmaModel.Statements.Step.LowExpansionAssembly
import Mathlib.Data.Nat.Choose.Sum

/-! Gathering the ordinary matrix walks for LowExpansionParts (L2010, L2038–L2048).

The interval cancellation is adapted from balaban-lean, `Balaban/Spine/FinalLFMobius.lean`,
under Apache-2.0. -/

public section

namespace SigmaModel

namespace LowExpansionAux

open Classical

/-- Boolean interval cancellation, adapted from
`SigmaModel/Proofs/Loc/Regions/CoverIncidences.lean`, itself adapted from balaban-lean,
`Balaban/Spine/FinalLFMobius.lean` (Apache 2.0). -/
private theorem incidence {A : Type} {V B : Finset A} (hVB : V ⊆ B) :
    ∑ U ∈ B.powerset.filter (fun U => V ⊆ U), (-1 : ℝ) ^ (U.card - V.card) =
      if V = B then 1 else 0 := by
  calc
    _ = ∑ W ∈ (B \ V).powerset, (-1 : ℝ) ^ W.card := by
      refine Finset.sum_nbij' (fun U => U \ V) (fun W => W ∪ V) ?_ ?_ ?_ ?_ ?_
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_powerset] at hU ⊢
        exact Finset.sdiff_subset_sdiff hU.1 le_rfl
      · intro W hW
        simp only [Finset.mem_filter, Finset.mem_powerset] at hW ⊢
        exact ⟨Finset.union_subset (hW.trans Finset.sdiff_subset) hVB,
          Finset.subset_union_right⟩
      · intro U hU
        exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hU).2
      · intro W hW
        rw [Finset.union_sdiff_right]
        exact Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hW) Finset.sdiff_disjoint)
      · intro U hU
        rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hU).2]
    _ = if B \ V = ∅ then 1 else 0 := by
      have h := congrArg (fun n : ℤ => (n : ℝ))
        (Finset.sum_powerset_neg_one_pow_card (x := B \ V))
      simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ite] using h
    _ = _ := by
      have h : B \ V = ∅ ↔ V = B :=
        ⟨fun h => hVB.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h),
          fun h => h ▸ Finset.sdiff_self _⟩
      rw [if_congr h] <;> rfl

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']

/-- The finite inclusion-exclusion sum over a ball recovers the restricted matrix expression. -/
theorem sum_walkSum_powerset (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (f : (R : Finset G') → X.freeIn s R → ℝ) (o : G') (B : Finset G') :
    ∑ P ∈ B.powerset, X.walkSum s f o P =
      ∑ x : X.freeIn s B, if X.T.blockOf X.g X.T' x = o then f B x else 0 := by
  classical
  let w (R : Finset G') :=
    ∑ x : X.freeIn s R, if X.T.blockOf X.g X.T' x = o then f R x else 0
  change _ = w B
  unfold StepOn.walkSum
  change (∑ P ∈ B.powerset, ∑ R ∈ P.powerset, (-1 : ℝ) ^ (P \ R).card * w R) = _
  rw [Finset.sum_comm' (t' := B.powerset)
    (s' := fun R => B.powerset.filter (fun P => R ⊆ P))]
  · have h (R : Finset G') (hR : R ∈ B.powerset) :
        ∑ P ∈ B.powerset.filter (fun P => R ⊆ P), (-1 : ℝ) ^ (P \ R).card * w R =
          if R = B then w R else 0 := by
      rw [← Finset.sum_mul]
      have he :
          (∑ P ∈ B.powerset.filter (fun P => R ⊆ P), (-1 : ℝ) ^ (P \ R).card) =
            ∑ P ∈ B.powerset.filter (fun P => R ⊆ P), (-1 : ℝ) ^ (P.card - R.card) := by
        apply Finset.sum_congr rfl
        intro P hP
        rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hP).2]
      rw [he, incidence (Finset.mem_powerset.mp hR)]
      split <;> simp
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
    simp
  · intro P R
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨hP, hR⟩ => ⟨⟨hP, hR⟩, hR.trans hP⟩, fun ⟨h, _⟩ => h⟩

end LowExpansionAux

end SigmaModel

