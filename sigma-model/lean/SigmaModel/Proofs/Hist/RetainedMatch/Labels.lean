module

public import SigmaModel.Defs.Hist.Words

/-!
# HistoryRetainedMatch: words over a common set of labels (P2:L1781–1837)

The pending sets depend only on the labels and the failure flags. A history has
at most twice as many attempts as failures times the largest neighbourhood. A
word over a set `K` of labels is placed on a grid through an embedding of `K`.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.HistoryRetainedMatch

open Hist

noncomputable section

section Pend

variable {K : Type} [DecidableEq K]

/-- One attempt acting on the pending set. -/
def pendStep (N : K → Finset K) (S A : Finset K) (a : K × Bool) : Finset K :=
  if a.2 then A ∪ (N a.1 ∩ S) else A.erase a.1

/-- The pending set after a list of attempts. -/
def pend (N : K → Finset K) (S : Finset K) (l : List (K × Bool)) : Finset K :=
  l.foldl (pendStep N S) S

theorem pend_subset (N : K → Finset K) (S : Finset K) (l : List (K × Bool)) :
    pend N S l ⊆ S := by
  have h : ∀ A, A ⊆ S → l.foldl (pendStep N S) A ⊆ S := by
    induction l with
    | nil => exact fun A hA => hA
    | cons a l ih =>
      intro A hA
      refine ih _ ?_
      unfold pendStep
      split_ifs
      · exact Finset.union_subset hA Finset.inter_subset_right
      · exact (Finset.erase_subset _ _).trans hA
  exact h S subset_rfl

theorem pend_map {J : Type} [DecidableEq J] (ι : K ↪ J) (N : J → Finset J)
    (NK : K → Finset K) (h : ∀ k l, l ∈ NK k ↔ ι l ∈ N (ι k)) (S : Finset K)
    (l : List (K × Bool)) :
    pend N (S.map ι) (l.map fun a => (ι a.1, a.2)) = (pend NK S l).map ι := by
  have step : ∀ A a, pendStep N (S.map ι) (A.map ι) (ι a.1, a.2) =
      (pendStep NK S A a).map ι := by
    intro A a
    have e : N (ι a.1) ∩ S.map ι = (NK a.1 ∩ S).map ι := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_map]
      constructor
      · rintro ⟨hj, s, hs, rfl⟩
        exact ⟨s, ⟨(h _ _).2 hj, hs⟩, rfl⟩
      · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
        exact ⟨(h _ _).1 h1, s, h2, rfl⟩
    unfold pendStep
    split_ifs
    · rw [e, Finset.map_union]
    · rw [Finset.map_erase]
  have key : ∀ A, (l.map fun a => (ι a.1, a.2)).foldl (pendStep N (S.map ι)) (A.map ι) =
      (l.foldl (pendStep NK S) A).map ι := by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih =>
      intro A
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, step, ih]
  exact key S

end Pend

variable {X Y B J : Type} [Fintype B] [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B} {rules : J → MoveRule X Y B block obsBlock n}
  {budget : ℕ}

/-- The labels and failure flags of a word. -/
def flags (g : Word rules (budget := budget)) : List (J × Bool) :=
  List.ofFn fun i => ((g.1.2.2 i).1, (g.2.2 i).isRight)

theorem isSome_getRight_eq {α β : Type*} (u : α ⊕ β) : u.getRight?.isSome = u.isRight := by
  cases u <;> rfl

omit [Fintype B] in
theorem pending_eq (g : Word rules (budget := budget)) (k : ℕ) :
    g.pending k = pend (neighbours rules) g.1.1 ((flags g).take k) := by
  have h : flags g = g.attempts.map fun a => (a.1, a.2.isSome) := by
    unfold flags Word.attempts
    rw [List.map_ofFn]
    congr 1
    funext i
    change _ = ((g.1.2.2 i).1, (g.2.2 i).getRight?.isSome)
    rw [isSome_getRight_eq]
  rw [h, ← List.map_take, pend, List.foldl_map]
  unfold Word.pending
  congr 1
  funext A a
  rcases a with ⟨j, _ | mark⟩ <;> rfl

omit [Fintype B] in
/-- P2:L1823–1837. The number of attempts of a history. -/
theorem attempts_le {g : Word rules (budget := budget)} {cap : ℕ} (hg : g.IsHistory cap)
    {M : ℕ} (hM : ∀ j ∈ g.1.failures, (neighbours rules j).card ≤ M) :
    g.1.2.1.val ≤ 2 * g.1.count * M := by
  classical
  obtain ⟨hv, -, hS, -⟩ := hg
  set m := g.1.2.1.val with hm
  set N := neighbours rules with hN
  let a : ℕ → ℕ := fun k => (g.pending k).card
  let cost : Fin m → ℕ := fun i => if (g.1.2.2 i).2 then M else 0
  have hmem : ∀ j, j ∈ N j := fun j => by simp [hN, neighbours]
  have hlen : (flags g).length = m := by
    unfold flags
    exact List.length_ofFn
  have step : ∀ i : Fin m, a (i.val + 1) + 1 ≤ a i.val + cost i := by
    intro i
    have hi := hv.2.1 i
    have hlab : (g.attempt i).1 = (g.1.2.2 i).1 := rfl
    have hflag : (g.2.2 i).isRight = (g.1.2.2 i).2 := by
      rw [← hi.2.1]
      exact (isSome_getRight_eq _).symm
    have hA : (g.1.2.2 i).1 ∈ g.pending i.val := hlab ▸ hi.1
    have hnext : g.pending (i.val + 1) =
        pendStep N g.1.1 (g.pending i.val) ((g.1.2.2 i).1, (g.1.2.2 i).2) := by
      have hil : i.val < (flags g).length := hlen.symm ▸ i.isLt
      rw [pending_eq, pending_eq, List.take_succ_eq_append_getElem hil, pend, List.foldl_append]
      have e : getElem (flags g) i.val hil = ((g.1.2.2 i).1, (g.1.2.2 i).2) := by
        simp only [flags, List.getElem_ofFn]
        exact Prod.ext rfl hflag
      rw [e]
      rfl
    change (g.pending (i.val + 1)).card + 1 ≤ (g.pending i.val).card + cost i
    rw [hnext]
    unfold pendStep
    by_cases hb : (g.1.2.2 i).2 = true
    · have hc : cost i = M := ite_eq_left hb
      have hfail : (g.1.2.2 i).1 ∈ g.1.failures :=
        Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, rfl⟩
      rw [ite_eq_left hb, hc]
      set A := g.pending i.val
      set j := (g.1.2.2 i).1
      have h1 : (A ∪ (N j ∩ g.1.1)).card ≤ A.card + ((N j).erase j).card := by
        refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
        intro x hx
        rcases Finset.mem_union.1 hx with h | h
        · exact Finset.mem_union_left _ h
        · by_cases hxj : x = j
          · exact Finset.mem_union_left _ (hxj ▸ hA)
          · exact Finset.mem_union_right _
              (Finset.mem_erase.2 ⟨hxj, (Finset.mem_inter.1 h).1⟩)
      have h2 := Finset.card_erase_add_one (hmem j)
      have h3 := hM j hfail
      omega
    · have hc : cost i = 0 := ite_eq_right hb
      rw [ite_eq_right hb, hc]
      dsimp only
      have := Finset.card_erase_add_one hA
      omega
  have hsum : ∀ k, (hk : k ≤ m) → a k + k ≤ a 0 + ∑ i : Fin k, cost (Fin.castLE hk i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := step ⟨k, hk⟩
      rw [Fin.sum_univ_castSucc]
      have e1 : (∑ i : Fin k, cost (Fin.castLE hk i.castSucc)) =
          ∑ i : Fin k, cost (Fin.castLE (Nat.le_of_succ_le hk) i) := rfl
      have e2 : cost (Fin.castLE hk (Fin.last k)) = cost ⟨k, hk⟩ := rfl
      rw [e1, e2]
      simp only at h2
      omega
  have hend : a m = 0 := by
    change (g.pending m).card = 0
    rw [hv.2.2, Finset.card_empty]
  have hcost : ∑ i : Fin m, cost i = g.1.count * M := by
    change (∑ i : Fin m, if (g.1.2.2 i).2 then M else 0) = _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    rfl
  have h0 : a 0 ≤ g.1.count * M := by
    have e : a 0 = g.1.1.card := rfl
    rw [e, hS]
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ M hM).trans ?_)
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    exact Finset.card_image_le
  have := hsum m le_rfl
  have e : (∑ i : Fin m, cost (Fin.castLE le_rfl i)) = ∑ i : Fin m, cost i := rfl
  rw [e, hcost, hend] at this
  rw [mul_assoc]
  omega

end
end SigmaModel.HistoryRetainedMatch
