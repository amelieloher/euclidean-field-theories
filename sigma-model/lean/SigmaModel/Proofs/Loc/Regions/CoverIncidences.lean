module

public import SigmaModel.Statements.Loc.Regions
import Mathlib.Data.Nat.Choose.Sum

/-!
# LocCoverIncidences (L2897-L2902)

The cancellation over a Boolean interval adapts balaban-lean,
`Balaban/Spine/FinalLFMobius.lean` (Apache License 2.0).
-/

public section

namespace SigmaModel

private theorem incidenceCoefficient {A : Type} [DecidableEq A] {V B : Finset A}
    (hVB : V ⊆ B) :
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

theorem LocCoverIncidences.proof : LocCoverIncidences.Stmt := by
  intro A _ _ weight required touch S _ hweight
  rw [hweight]
  let B := touch ∩ S
  let f := fun V => weight (required ∪ V)
  change f B = ∑ U ∈ B.powerset, ∑ V ∈ U.powerset,
    (-1 : ℝ) ^ (U.card - V.card) * f V
  rw [Finset.sum_comm' (t' := B.powerset)
    (s' := fun V => B.powerset.filter (fun U => V ⊆ U))]
  · have h (V : Finset A) (hV : V ∈ B.powerset) :
        ∑ U ∈ B.powerset.filter (fun U => V ⊆ U),
          (-1 : ℝ) ^ (U.card - V.card) * f V = if V = B then f V else 0 := by
      rw [← Finset.sum_mul, incidenceCoefficient (Finset.mem_powerset.mp hV)]
      split <;> simp
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
    simp
  · intro U V
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨hU, hV⟩ => ⟨⟨hU, hV⟩, hV.trans hU⟩, fun ⟨h, _⟩ => h⟩

end SigmaModel
