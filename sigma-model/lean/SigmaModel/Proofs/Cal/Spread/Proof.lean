module

public import SigmaModel.Proofs.Cal.Spread.Trace

/-!
# `CalSpread`, P2:L4636–4638
A discrepancy of two runs with the same seeds comes along a simple path of failing labels. The
priority induction is run on the closed neighbourhood of the failing labels which can be reached
from the set where the outputs are compared: both runs, restricted to this neighbourhood, are the
same trace of the priority process.
-/

public section

namespace SigmaModel

open Compact Hist MeasureTheory

namespace CalSpread

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A valid run whose marks are drawn by `D` is a complete legal trace of its selection, and every
failed attempt is at a selected failing label. -/
private lemma word_trace (D : Driver d) {S : Finset J} {r : State X Y n} (g : d.Word)
    (hv : g.Valid) (hS : g.1.1 = S) (hp : ∀ j ∈ S, g.priority j = D.prio j)
    (hdraw : ∀ i : Fin g.1.2.1.val, (g.attempt i).2 =
      D.draw (g.attempt i).1 (runState r (g.attempts.take i.val)) ((d.index g i).2 - 1)) :
    D.Legal S r g.attempts ∧ pend d S g.attempts = ∅ ∧
      ∀ a ∈ g.attempts, a.2.isSome → a.1 ∈ g.1.failures ∧ a.1 ∈ S := by
  have hpend : ∀ k, g.pending k = pend d S (g.attempts.take k) := fun k => by
    subst hS
    unfold Word.pending pend
    refine List.foldl_ext _ _ _ fun A a _ => ?_
    obtain ⟨j, _ | mark⟩ := a <;> rfl
  have hlen : g.attempts.length = g.1.2.1.val := by simp [Word.attempts]
  have hget : ∀ (i : ℕ) (hi : i < g.attempts.length),
      getElem g.attempts i hi = g.attempt ⟨i, hlen ▸ hi⟩ := fun i hi => by
    simp [Word.attempts]
  have hlegal : D.Legal S r g.attempts := by
    intro w a h
    have hi : w.length < g.attempts.length := by
      have := h.length_le
      simp only [List.length_append, List.length_singleton] at this
      omega
    have hw : g.attempts.take w.length = w :=
      (List.prefix_iff_eq_take.1 ((List.prefix_append w [a]).trans h)).symm
    have ha : a = g.attempt ⟨w.length, hlen ▸ hi⟩ := by
      rw [← hget w.length hi, ← h.getElem (by simp)]
      simp
    obtain ⟨h1, -, h2⟩ := hv.2.1 ⟨w.length, hlen ▸ hi⟩
    simp only [hpend, hw, ← ha] at h1 h2
    have hprio : ∀ k ∈ pend d S w, g.priority k = D.prio k := fun k hk =>
      hp k (pend_subset S w hk)
    refine ⟨h1, fun k hk => ?_, ?_⟩
    · have := h2 k hk
      rwa [hprio k hk, hprio _ h1] at this
    · have e := hdraw ⟨w.length, hlen ▸ hi⟩
      have hidx : (d.index g ⟨w.length, hlen ▸ hi⟩).2 - 1 = tries d w a.1 := by
        simp only [StepData.index, hw, ← ha, Nat.add_sub_cancel, tries]
      rw [hidx] at e
      simp only [hw] at e
      subst ha
      exact Sigma.ext rfl (heq_of_eq e)
  refine ⟨hlegal, ?_, fun a ha hs => ⟨?_, D.legal_mem hlegal a ha⟩⟩
  · have h := hv.2.2
    rwa [hpend, List.take_of_length_le (le_of_eq hlen)] at h
  · obtain ⟨i, hi⟩ := List.mem_ofFn.1 ha
    refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [← (hv.2.1 i).2.1, hi]
      exact hs
    · exact congrArg Sigma.fst hi

/-- `j` is the end of a simple path of labels in `F` which starts at a patch meeting `A`. -/
private def Reach (d : StepData X Y (Site R R) J n) (A : Finset (Site R R)) (F : Finset J)
    (j : J) : Prop :=
  ∃ l : List J, l.Nodup ∧ l.IsChain (squareAdjacent d.rules) ∧ (∀ i ∈ l, i ∈ F) ∧
    (∃ h ∈ l.head?, ((d.rules h).patch ∩ A).Nonempty) ∧ j ∈ l.getLast?

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private lemma reach_start {A : Finset (Site R R)} {F : Finset J} {j : J} (hj : j ∈ F)
    (hA : ((d.rules j).patch ∩ A).Nonempty) : Reach d A F j :=
  ⟨[j], List.nodup_singleton _, List.isChain_singleton _, by simpa using hj,
    ⟨j, rfl, hA⟩, rfl⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private lemma reach_step {A : Finset (Site R R)} {F : Finset J} {j k : J}
    (hj : Reach d A F j) (hk : k ∈ F) (hadj : squareAdjacent d.rules j k) :
    Reach d A F k := by
  obtain ⟨l, hnd, hch, hF, ⟨h, hh, hA⟩, hlast⟩ := hj
  by_cases hkl : k ∈ l
  · obtain ⟨s, t, rfl⟩ := List.mem_iff_append.1 hkl
    have hpre : s ++ [k] <+: s ++ k :: t := ⟨t, by simp⟩
    refine ⟨s ++ [k], hnd.sublist hpre.sublist, hch.prefix hpre,
      fun i hi => hF i (hpre.subset hi), ⟨h, ?_, hA⟩, by simp⟩
    cases s <;> simpa using hh
  · refine ⟨l ++ [k], ?_, ?_, ?_, ⟨h, ?_, hA⟩, by simp⟩
    · exact List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun a ha b hb e => by
        rw [List.mem_singleton.1 hb] at e
        exact hkl (e ▸ ha)⟩
    · refine hch.append (List.isChain_singleton _) fun x hx y hy => ?_
      obtain rfl : x = j := Option.mem_unique hx hlast
      obtain rfl : k = y := by simpa using hy
      exact hadj
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact hF i hi
      · rwa [List.mem_singleton.1 hi]
    · cases l <;> simp_all

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Two complete legal traces with the same driver agree on `A`, if no reachable failing label has
a neighbour with a different selection or a different input. -/
private lemma outputs_agree (D : Driver d) (hloc : ∀ j, (d.rules j).Local)
    {S T F : Finset J} {A : Finset (Site R R)} {r r' : State X Y n}
    {l l' : List (Attempt d.rules)} (hl : D.Legal S r l) (hl' : D.Legal T r' l')
    (he : pend d S l = ∅) (he' : pend d T l' = ∅)
    (hF : ∀ a ∈ l, a.2.isSome → a.1 ∈ F ∧ a.1 ∈ S)
    (hF' : ∀ a ∈ l', a.2.isSome → a.1 ∈ F ∧ a.1 ∈ T)
    (hA : d.Agree A r r')
    (hgood : ∀ j, Reach d A F j → ∀ k ∈ neighbours d.rules j,
      (k ∈ S ↔ k ∈ T) ∧ (k ∈ S → d.Agree (d.rules k).patch r r')) :
    d.Agree A (runState r l) (runState r' l') := by
  classical
  let N : Finset J :=
    Finset.univ.filter fun k => ∃ j, Reach d A F j ∧ k ∈ neighbours d.rules j
  have hN : ∀ k, k ∈ N ↔ ∃ j, Reach d A F j ∧ k ∈ neighbours d.rules j := by simp [N]
  have hreachN : ∀ j, Reach d A F j → j ∈ N := fun j hj =>
    (hN j).2 ⟨j, hj, mem_neighbours.2 (Or.inl rfl)⟩
  have closed : ∀ i ∈ F, ∀ k ∈ N, i ∈ neighbours d.rules k → i ∈ N := by
    intro i hi k hk hik
    obtain ⟨j, hj, hkj⟩ := (hN k).1 hk
    exact hreachN i (reach_step hj hi
      ⟨k, Finset.mem_inter.2 ⟨hkj, mem_neighbours_comm.1 hik⟩⟩)
  have hM : T.filter (· ∈ N) = S.filter (· ∈ N) := by
    ext k
    simp only [Finset.mem_filter]
    refine and_congr_left fun hk => ?_
    obtain ⟨j, hj, hkj⟩ := (hN k).1 hk
    exact (hgood j hj k hkj).1.symm
  have hV : d.Agree (patches d (S.filter (· ∈ N))) r r' := by
    intro z hz
    obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨hkS, hkN⟩ := Finset.mem_filter.1 hk
    obtain ⟨j, hj, hkj⟩ := (hN k).1 hkN
    exact (hgood j hj k hkj).2 hkS z hzk
  obtain ⟨h1, h2, h3⟩ := D.legal_filter hloc N hl
    (fun a ha hs k hk h => closed _ (hF a ha hs).1 k hk h)
  obtain ⟨h1', h2', h3'⟩ := D.legal_filter hloc N hl'
    (fun a ha hs k hk h => closed _ (hF' a ha hs).1 k hk h)
  rw [he, Finset.filter_empty] at h2
  rw [he', Finset.filter_empty, hM] at h2'
  rw [hM] at h1' h3'
  have heq := D.legal_unique hloc hV h1 h1' h2 h2'
  rw [← heq] at h3'
  have hrun := runState_agree hloc (l.filter fun a => a.1 ∈ N)
    (fun a ha => patch_subset_patches (D.legal_mem h1 a ha)) hV
  intro z hz
  by_cases hm : ∃ a ∈ l ++ l', a.2.isSome ∧ d.blockOf z ∈ (d.rules a.1).moving
  · obtain ⟨a, ha, hs, hmv⟩ := hm
    have hzp : d.blockOf z ∈ (d.rules a.1).patch := (hloc a.1).1 hmv
    have haM : a.1 ∈ S.filter (· ∈ N) := by
      have hsel : a.1 ∈ F ∧ (a.1 ∈ S ∨ a.1 ∈ T) := by
        rcases List.mem_append.1 ha with h | h
        · exact ⟨(hF a h hs).1, Or.inl (hF a h hs).2⟩
        · exact ⟨(hF' a h hs).1, Or.inr (hF' a h hs).2⟩
      have haN : a.1 ∈ N := hreachN _ (reach_start hsel.1
        ⟨_, Finset.mem_inter.2 ⟨hzp, hz⟩⟩)
      rcases hsel.2 with h | h
      · exact Finset.mem_filter.2 ⟨h, haN⟩
      · exact hM ▸ Finset.mem_filter.2 ⟨h, haN⟩
    have hzV := patch_subset_patches haM hzp
    exact (h3 z hzV).trans ((hrun z hzV).trans (h3' z hzV).symm)
  · rw [runState_unmoved hloc r l z fun a ha hs h =>
        hm ⟨a, List.mem_append_left _ ha, hs, h⟩,
      runState_unmoved hloc r' l' z fun a ha hs h =>
        hm ⟨a, List.mem_append_right _ ha, hs, h⟩]
    exact hA z hz

end CalSpread

/-- P2:L4636–4638. -/
theorem CalSpread.proof : CalSpread.Stmt := by
  intro n _ C P c₀ cPath _ _ _ R _ _ X Y J _ _ _ _ _ _ d hr _ G hG r r' hw hw'
  obtain ⟨draw, hdraw, hrun⟩ := hG
  filter_upwards [hrun r hw, hrun r' hw'] with u hu hu'
  intro S T A hA hne
  by_contra hcon
  let D : CalSpread.Driver d :=
    { prio := fun j => ((u j).1 : ℝ)
      draw := fun j s k => draw j s ((u j).2 k)
      local_draw := fun j s s' k h => hdraw j s s' _ h }
  obtain ⟨hv, hS, hp, hd⟩ := hu S
  obtain ⟨hv', hT, hp', hd'⟩ := hu' T
  obtain ⟨hl, he, hF⟩ := CalSpread.word_trace D (G S (r,u)) hv hS hp hd
  obtain ⟨hl', he', hF'⟩ := CalSpread.word_trace D (G T (r',u)) hv' hT hp' hd'
  refine hne (CalSpread.outputs_agree D hr.locality
    (F := (G S (r,u)).1.failures ∪ (G T (r',u)).1.failures) hl hl' he he'
    (fun a ha hs => ⟨Finset.mem_union_left _ (hF a ha hs).1, (hF a ha hs).2⟩)
    (fun a ha hs => ⟨Finset.mem_union_right _ (hF' a ha hs).1, (hF' a ha hs).2⟩)
    hA fun j hj k hk => ?_)
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := hj
  refine ⟨?_, fun hkS => ?_⟩
  · by_contra h
    exact hcon ⟨l, h1, h2, h3, h4, j, h5, k, hk, Or.inl h⟩
  · by_contra h
    exact hcon ⟨l, h1, h2, h3, h4, j, h5, k, hk, Or.inr ⟨hkS, h⟩⟩

end SigmaModel
