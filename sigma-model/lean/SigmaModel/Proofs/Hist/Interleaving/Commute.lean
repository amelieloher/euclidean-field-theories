module

public import SigmaModel.Defs.Compact.Moves

/-!
# Commutation of marked moves and reordering of words

General facts used for `HistoryInterleaving` (P2:L1835–1845): moves of local rules with
disjoint patches commute, a word of attempts is inverted by the inverse maps in reverse
order, and letters of different classes which commute can be grouped by class.
-/

public section

namespace SigmaModel.HistoryInterleaving

open Compact

/-- Moves of local rules with disjoint patches commute. P2:L1839. -/
theorem map_comm {X Y B : Type*} [DecidableEq B] {block : X → B} {obsBlock : Y → B} {n : ℕ}
    {S T : MoveRule X Y B block obsBlock n} (hS : S.Local) (hT : T.Local)
    (h : Disjoint S.patch T.patch) (s : S.Mark) (t : T.Mark) (r : Config X n × Config Y n) :
    S.map s (T.map t r) = T.map t (S.map s r) := by
  obtain ⟨hSm, hS1, hS2, hSd⟩ := hS
  obtain ⟨hTm, hT1, hT2, hTd⟩ := hT
  have hST : ∀ x ∈ S.patch, x ∉ T.moving := fun x hx hx' =>
    Finset.disjoint_left.mp h hx (hTm hx')
  have hTS : ∀ x ∈ T.patch, x ∉ S.moving := fun x hx hx' =>
    Finset.disjoint_left.mp h (hSm hx') hx
  have dS := hSd (T.map t r) r (fun x hx => hT1 r t x (hST _ hx))
    (fun y hy => hT2 r t y (hST _ hy))
  have dT := hTd (S.map s r) r (fun x hx => hS1 r s x (hTS _ hx))
    (fun y hy => hS2 r s y (hTS _ hy))
  refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
  · by_cases hx : block x ∈ S.moving
    · rw [dS.2.2.1 s x hx, hT1 _ t x (hST _ (hSm hx))]
    · rw [hS1 _ s x hx]
      by_cases hx' : block x ∈ T.moving
      · rw [dT.2.2.1 t x hx']
      · rw [hT1 _ t x hx', hT1 _ t x hx', hS1 _ s x hx]
  · by_cases hy : obsBlock y ∈ S.moving
    · rw [dS.2.2.2 s y hy, hT2 _ t y (hST _ (hSm hy))]
    · rw [hS2 _ s y hy]
      by_cases hy' : obsBlock y ∈ T.moving
      · rw [dT.2.2.2 t y hy']
      · rw [hT2 _ t y hy', hT2 _ t y hy', hS2 _ s y hy]

section Words

variable {X Y B J : Type*} [DecidableEq B] {block : X → B} {obsBlock : Y → B} {n : ℕ}
  {rules : J → MoveRule X Y B block obsBlock n}

/-- Successful attempts can be removed from a word without changing its end state. -/
theorem runState_filter_isSome (l : List (Attempt rules)) (r : Config X n × Config Y n) :
    runState r (l.filter fun a => a.2.isSome) = runState r l := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨j, m⟩ := a
    cases m with
    | none => simpa [runState, attemptMap] using ih r
    | some m => simpa [runState] using ih _

/-- The inverse maps of a word, applied in reverse order, recover the initial state. -/
theorem foldl_reverse_symm_runState (l : List (Attempt rules)) (r : Config X n × Config Y n) :
    l.reverse.foldl (fun z a => (attemptMap a).symm z) (runState r l) = r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    have h : runState r (a :: l) = runState (attemptMap a r) l := by simp [runState]
    rw [h, List.reverse_cons, List.foldl_append, ih]
    simp

end Words

section Reorder

variable {α σ κ : Type*} (f : σ → α → σ)

/-- A letter which commutes with all letters of a word can be moved through it. -/
theorem foldl_apply_comm (a : α) (l : List α) (s : σ)
    (h : ∀ x ∈ l, ∀ z, f (f z a) x = f (f z x) a) :
    l.foldl f (f s a) = f (l.foldl f s) a := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, List.foldl_cons, h x List.mem_cons_self]
    exact ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- If the letters with `p` commute with those without, they can be applied first. -/
theorem foldl_filter_append (p : α → Bool) (l : List α) (s : σ)
    (h : ∀ x ∈ l, ∀ y ∈ l, p x = true → p y = false → ∀ z, f (f z y) x = f (f z x) y) :
    l.foldl f s = (l.filter p ++ l.filter fun x => !p x).foldl f s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have ht := ih (f s a) fun x hx y hy =>
      h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    by_cases ha : p a = true
    · simpa [List.filter_cons, ha] using ht
    · rw [Bool.not_eq_true] at ha
      have hc := foldl_apply_comm f a (l.filter p) s fun x hx =>
        h x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1) a List.mem_cons_self
          (List.mem_filter.mp hx).2 ha
      rw [List.foldl_cons, ht, List.filter_cons_of_neg (by simp [ha]),
        List.filter_cons_of_pos (by simp [ha]), List.foldl_append, List.foldl_append,
        List.foldl_cons, hc]

/-- Letters of different classes commute: a word can be applied class after class, in any
order of the classes. -/
theorem foldl_flatMap_classes [DecidableEq κ] (c : α → κ) (ks : List κ) (l : List α) (s : σ)
    (hk : ks.Nodup) (hm : ∀ x ∈ l, c x ∈ ks)
    (h : ∀ x ∈ l, ∀ y ∈ l, c x ≠ c y → ∀ z, f (f z y) x = f (f z x) y) :
    l.foldl f s = (ks.flatMap fun k => l.filter fun x => decide (c x = k)).foldl f s := by
  induction ks generalizing l s with
  | nil =>
    have : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => List.not_mem_nil (hm x hx)
    subst this
    rfl
  | cons k ks ih =>
    obtain ⟨hk1, hk2⟩ := List.nodup_cons.mp hk
    have hf : (ks.flatMap fun k' => l.filter fun x => decide (c x = k')) =
        ks.flatMap fun k' => (l.filter fun x => !decide (c x = k)).filter
          fun x => decide (c x = k') := by
      refine List.flatMap_congr fun k' hk' => ?_
      rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      by_cases hx : c x = k'
      · have : k' ≠ k := fun e => hk1 (e ▸ hk')
        simp [hx, this]
      · simp [hx]
    rw [foldl_filter_append f (fun x => decide (c x = k)) l s ?_, List.flatMap_cons,
      List.foldl_append, List.foldl_append, hf]
    · refine ih _ _ hk2 (fun x hx => ?_) fun x hx y hy =>
        h x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
      obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      exact (List.mem_cons.mp (hm x hx1)).resolve_left (by simpa using hx2)
    · intro x hx y hy hpx hpy
      refine h x hx y hy fun e => ?_
      simp only [decide_eq_true_eq] at hpx
      simp [← e, hpx] at hpy

end Reorder

end SigmaModel.HistoryInterleaving
