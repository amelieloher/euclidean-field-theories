module

public import SigmaModel.Proofs.Hist.LocalAgreement.Retained
public import SigmaModel.Proofs.Hist.LocalAgreement.Coverage
import Mathlib.Data.Finset.Sort

/-!
# Removing one history changes a reconstruction only on its sites

Used for `DelFinalHistories` (l.del.final, P2:L3850–3866): the deletion differences of the
density of the common history law.
-/

public section

namespace SigmaModel.DelFinalHistories

open Hist Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
private theorem inverse_attempt_agree (hd : RuleProperties d C P c₀ cPath)
    (a : Attempt d.rules) {B : Finset (Site R R)} {r r' : State X Y n} (h : d.Agree B r r') :
    d.Agree B ((attemptMap a).symm r) ((attemptMap a).symm r') := by
  intro z hz
  rcases a with ⟨j, _ | mark⟩
  · exact h z hz
  · have hxy := (hd.blockMap j mark).2 (d.blockOf z) r r'
      (fun x hx => h (Sum.inl x) (by simpa [StepData.blockOf, hx] using hz))
      (fun y hy => h (Sum.inr y) (by simpa [StepData.blockOf, hy] using hz))
    rcases z with x | y
    · exact hxy.1 x rfl
    · exact hxy.2 y rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- The inverse of one word preserves agreement on any set of blocks. -/
theorem word_undo_agree (hd : RuleProperties d C P c₀ cPath) (g : d.Word)
    {B : Finset (Site R R)} {r r' : State X Y n} (h : d.Agree B r r') :
    d.Agree B (g.undo r) (g.undo r') := by
  unfold Word.undo
  generalize g.attempts.reverse = w
  induction w generalizing r r' with
  | nil => exact h
  | cons a w ih => exact ih (inverse_attempt_agree hd a h)

omit [DecidableEq X] [DecidableEq Y] in
private theorem inverse_attempt_fixed (hd : RuleProperties d C P c₀ cPath)
    (a : Attempt d.rules) (r : State X Y n) (z : X ⊕ Y)
    (hz : d.blockOf z ∉ (d.rules a.1).patch) :
    joinState ((attemptMap a).symm r) z = joinState r z := by
  rcases a with ⟨j, _ | mark⟩
  · simp [attemptMap]
  · obtain ⟨u, hu⟩ : ∃ u, u = ((d.rules j).map mark).symm r := ⟨_, rfl⟩
    have hv : (d.rules j).map mark u = r := by rw [hu]; exact Equiv.apply_symm_apply _ _
    have hm : d.blockOf z ∉ (d.rules j).moving := fun h => hz ((hd.locality j).1 h)
    change joinState (((d.rules j).map mark).symm r) z = joinState r z
    rw [← hu]
    rcases z with x | y
    · have h := (hd.locality j).2.1 u mark x hm
      rw [hv] at h
      exact h.symm
    · have h := (hd.locality j).2.2.1 u mark y hm
      rw [hv] at h
      exact h.symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem pending_subset (g : d.Word) (k : ℕ) : g.pending k ⊆ g.1.1 := by
  unfold Word.pending
  have preserve {S : Type} {T : Type} (p : S → Prop) (f : S → T → S)
      (hf : ∀ s a, p s → p (f s a)) (s : S) (w : List T) (hs : p s) :
      p (w.foldl f s) := by
    induction w generalizing s with
    | nil => exact hs
    | cons a w ih => exact ih _ (hf s a hs)
  refine preserve (fun S : Finset J => S ⊆ g.1.1) _ ?_ _ _ (Finset.Subset.rfl)
  intro S a hS
  cases a.2
  · exact (Finset.erase_subset _ _).trans hS
  · exact Finset.union_subset hS Finset.inter_subset_right

omit [DecidableEq X] [DecidableEq Y] in
/-- The inverse of one word fixes every variable off its sites. -/
theorem word_undo_fixed (hd : RuleProperties d C P c₀ cPath) (g : d.Word) (hg : g.Valid)
    (r : State X Y n) : d.Agree (Finset.univ \ g.sites) r (g.undo r) := by
  intro z hz
  have hzg : d.blockOf z ∉ g.sites := (Finset.mem_sdiff.1 hz).2
  have hw : ∀ a ∈ g.attempts.reverse, d.blockOf z ∉ (d.rules a.1).patch := by
    intro a ha hz'
    rw [List.mem_reverse, Word.attempts, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact hzg (Finset.mem_biUnion.2 ⟨_, pending_subset g i.val (hg.2.1 i).1, hz'⟩)
  unfold Word.undo
  generalize g.attempts.reverse = w at hw
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    exact (inverse_attempt_fixed hd a r z (hw a List.mem_cons_self)).symm.trans
      (ih _ fun b hb => hw b (List.mem_cons_of_mem _ hb))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem memberList_eq (γ : d.Collection) :
    memberList γ = (Finset.univ.sort (· ≤ ·)).filterMap fun j => (γ j).getRight? := by
  have hs : (members γ).sort (· ≤ ·) =
      (Finset.univ.sort (· ≤ ·)).filter fun j => (γ j).isRight := by
    have hnd : ((Finset.univ.sort (· ≤ ·)).filter fun j => (γ j).isRight).Nodup :=
      (Finset.sort_nodup _ _).filter _
    have ht : ((Finset.univ.sort (· ≤ ·)).filter fun j => (γ j).isRight).toFinset = members γ := by
      ext j
      simp [members]
    rw [← ht]
    exact (List.toFinset_sort (· ≤ ·) hnd).2 ((Finset.pairwise_sort _ _).filter _)
  unfold memberList
  rw [hs, List.filterMap_filter]
  refine List.filterMap_congr fun j _ => ?_
  cases γ j <;> rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- Erasing one history changes the reconstructed state only on the sites of that history. -/
theorem undo_erase_agree (hd : RuleProperties d C P c₀ cPath) (γ : d.Collection) {j : J}
    {g : d.Word} (hj : γ j = Sum.inr g) (hg : g.Valid) (r : State X Y n) :
    d.Agree (Finset.univ \ g.sites) (Collection.undo (Collection.erase γ j) r)
      (Collection.undo γ r) := by
  have main : ∀ (l : List J) (z z' : State X Y n), d.Agree (Finset.univ \ g.sites) z z' →
      d.Agree (Finset.univ \ g.sites)
        ((l.filterMap fun k => (Collection.erase γ j k).getRight?).foldl
          (fun w h => h.undo w) z)
        ((l.filterMap fun k => (γ k).getRight?).foldl (fun w h => h.undo w) z') := by
    intro l
    induction l with
    | nil => exact fun z z' h => h
    | cons k l ih =>
      intro z z' h
      by_cases hk : k = j
      · subst hk
        have e1 : (Collection.erase γ k k).getRight? = none := by simp [Collection.erase]
        have e2 : (γ k).getRight? = some g := by rw [hj]; rfl
        rw [List.filterMap_cons_none (by exact e1), List.filterMap_cons_some (by exact e2),
          List.foldl_cons]
        exact ih _ _ fun a ha => (h a ha).trans (word_undo_fixed hd g hg z' a ha)
      · have e : Collection.erase γ j k = γ k := by
          unfold Collection.erase
          exact Function.update_of_ne hk _ _
        rcases hγk : γ k with a | w
        · rw [List.filterMap_cons_none (by simp [e, hγk]),
            List.filterMap_cons_none (by simp [hγk])]
          exact ih _ _ h
        · rw [List.filterMap_cons_some (b := w) (by simp [e, hγk]),
            List.filterMap_cons_some (b := w) (by simp [hγk]), List.foldl_cons, List.foldl_cons]
          exact ih _ _ (word_undo_agree hd w h)
  unfold Collection.undo
  rw [memberList_eq, memberList_eq]
  exact main _ r r fun _ _ => rfl

end
end SigmaModel.DelFinalHistories
