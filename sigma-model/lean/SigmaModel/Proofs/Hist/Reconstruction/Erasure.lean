module

public import SigmaModel.Proofs.Hist.Reconstruction.Locality
public import SigmaModel.Proofs.Hist.Reconstruction.Schedule
public import SigmaModel.Defs.Hist.Weights

/-!
# Erasing compelled successes (P2:L1781, L4622–4628)

A schedule in which the labels outside `S` only succeed is determined by its attempts in
`S`, and every schedule on `S` extends to one. The forward density with these successes
compelled is the forward density of the erased word.
-/

@[expose] public section

namespace SigmaModel.HistoryRestrictedRun

open Compact Hist HistorySupportedReconstruction MoveEndCounts

/-! ### Schedules -/

section Schedules

variable {J : Type*} [LinearOrder J] {nb : J → Finset J} {p : J → ℝ} {S : Finset J}

/-- The labels outside `S` only succeed. -/
def Out (S : Finset J) (l : List (J × Bool)) : Prop := ∀ a ∈ l, a.1 ∉ S → a.2 = false

/-- The attempts at the labels of `S`. -/
def erase (S : Finset J) (l : List (J × Bool)) : List (J × Bool) :=
  l.filter fun a => decide (a.1 ∈ S)

theorem erase_cons_mem {a : J × Bool} (ha : a.1 ∈ S) (l : List (J × Bool)) :
    erase S (a :: l) = a :: erase S l := by
  simp [erase, ha]

theorem erase_cons_out {a : J × Bool} (ha : a.1 ∉ S) (l : List (J × Bool)) :
    erase S (a :: l) = erase S l := by
  simp [erase, ha]

theorem step_inter {A : Finset J} {a : J × Bool} :
    HistorySupportedReconstruction.step (fun j => nb j ∩ S) (A ∩ S) a =
      HistorySupportedReconstruction.step nb A a ∩ S := by
  unfold HistorySupportedReconstruction.step
  split
  · rw [Finset.union_inter_distrib_right]
  · rw [Finset.erase_inter]

theorem step_inter_out {A : Finset J} {a : J × Bool} (ha : a.1 ∉ S) (ha2 : a.2 = false) :
    HistorySupportedReconstruction.step nb A a ∩ S = A ∩ S := by
  unfold HistorySupportedReconstruction.step
  rw [ha2]
  simp only [Bool.false_eq_true, ite_false]
  rw [Finset.erase_inter, Finset.erase_eq_of_notMem]
  exact fun h => ha (Finset.mem_inter.1 h).2

theorem sched_erase {A : Finset J} {l : List (J × Bool)} (h : Sched nb p A l)
    (ho : Out S l) : Sched (fun j => nb j ∩ S) p (A ∩ S) (erase S l) := by
  induction l generalizing A with
  | nil =>
    change A ∩ S = ∅
    rw [show A = ∅ from h, Finset.empty_inter]
  | cons a l ih =>
    have hl : Out S l := fun b hb => ho b (List.mem_cons_of_mem _ hb)
    have hi := ih h.2.2 hl
    by_cases ha : a.1 ∈ S
    · rw [erase_cons_mem ha]
      refine ⟨Finset.mem_inter.2 ⟨h.1, ha⟩, fun k hk => h.2.1 k (Finset.mem_inter.1 hk).1, ?_⟩
      rwa [step_inter]
    · rw [erase_cons_out ha]
      rwa [step_inter_out ha (ho a List.mem_cons_self ha)] at hi

theorem sched_unique {A : Finset J} {l l' : List (J × Bool)} (h : Sched nb p A l)
    (h' : Sched nb p A l') (ho : Out S l) (ho' : Out S l') (he : erase S l = erase S l') :
    l = l' := by
  induction l generalizing A l' with
  | nil =>
    rw [show A = ∅ from h] at h'
    rw [sched_empty h']
  | cons a l ih =>
    cases l' with
    | nil => exact absurd ((show A = ∅ from h') ▸ h.1) (Finset.notMem_empty _)
    | cons b l' =>
      have hab : a.1 = b.1 :=
        key_injective (le_antisymm (h.2.1 _ h'.1) (h'.2.1 _ h.1))
      have hl : Out S l := fun c hc => ho c (List.mem_cons_of_mem _ hc)
      have hl' : Out S l' := fun c hc => ho' c (List.mem_cons_of_mem _ hc)
      have hhead : a = b ∧ erase S l = erase S l' := by
        by_cases ha : a.1 ∈ S
        · rw [erase_cons_mem ha, erase_cons_mem (hab ▸ ha : b.1 ∈ S)] at he
          exact List.cons.inj he
        · have hb : b.1 ∉ S := hab ▸ ha
          rw [erase_cons_out ha, erase_cons_out hb] at he
          exact ⟨Prod.ext hab ((ho a List.mem_cons_self ha).trans
            (ho' b List.mem_cons_self hb).symm), he⟩
      obtain ⟨rfl, ht⟩ := hhead
      rw [ih h.2.2 h'.2.2 hl hl' ht]

/-- The next label of a schedule outside `S`, if it comes first, succeeds. -/
theorem exists_success {A : Finset J} {lt : List (J × Bool)} {m : J} (hm : m ∈ A)
    (hmin : ∀ k ∈ A, key p m ≤ key p k) (hmS : m ∉ S)
    (h : ∃ l, Sched nb p (A.erase m) l ∧ Out S l ∧ erase S l = lt) :
    ∃ l, Sched nb p A l ∧ Out S l ∧ erase S l = lt := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨(m, false) :: l, ⟨hm, hmin, ?_⟩, fun a ha => ?_, ?_⟩
  · simpa [HistorySupportedReconstruction.step] using h1
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact fun _ => rfl
    · exact h2 a ha
  · rw [erase_cons_out (show (m, false).1 ∉ S from hmS), h3]

theorem sched_extend {lt : List (J × Bool)} {A : Finset J}
    (h : Sched (fun j => nb j ∩ S) p (A ∩ S) lt) :
    ∃ l, Sched nb p A l ∧ Out S l ∧ erase S l = lt := by
  induction lt generalizing A with
  | nil =>
    change A ∩ S = ∅ at h
    induction hc : A.card using Nat.strong_induction_on generalizing A with
    | _ c ih =>
      rcases A.eq_empty_or_nonempty with rfl | hne
      · exact ⟨[], rfl, fun a ha => absurd ha List.not_mem_nil, rfl⟩
      obtain ⟨m, hm, hmin⟩ := A.exists_min_image (key p) hne
      have hmS : m ∉ S := fun hmS =>
        Finset.notMem_empty m (h ▸ Finset.mem_inter.2 ⟨hm, hmS⟩)
      refine exists_success hm hmin hmS (ih _ (hc ▸ Finset.card_erase_lt_of_mem hm) ?_ rfl)
      rw [Finset.erase_inter, h, Finset.erase_empty]
  | cons a lt iht =>
    induction hc : A.card using Nat.strong_induction_on generalizing A with
    | _ c ih =>
      have haA : a.1 ∈ A ∩ S := h.1
      obtain ⟨m, hm, hmin⟩ := A.exists_min_image (key p) ⟨a.1, (Finset.mem_inter.1 haA).1⟩
      by_cases hmS : m ∈ S
      · have hma : m = a.1 := key_injective (le_antisymm
          (hmin _ (Finset.mem_inter.1 haA).1) (h.2.1 m (Finset.mem_inter.2 ⟨hm, hmS⟩)))
        subst hma
        have h' := h.2.2
        rw [step_inter] at h'
        obtain ⟨l, h1, h2, h3⟩ := iht h'
        refine ⟨a :: l, ⟨hm, hmin, h1⟩, fun b hb => ?_, ?_⟩
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact fun hn => absurd hmS hn
          · exact h2 b hb
        · rw [erase_cons_mem hmS, h3]
      · refine exists_success hm hmin hmS (ih _ (hc ▸ Finset.card_erase_lt_of_mem hm) ?_ rfl)
        rwa [Finset.erase_inter, Finset.erase_eq_of_notMem]
        exact fun hn => hmS (Finset.mem_inter.1 hn).2

end Schedules

/-! ### Densities -/

section Densities

variable {X Y B J : Type} [DecidableEq B] [LinearOrder J] {n : ℕ} {block : X → B}
  {obs : Y → B} {rules : J → MoveRule X Y B block obs n}

/-- The number of attempts at a label among `pre`. -/
def tries (pre : List (Attempt rules)) (j : J) : ℕ :=
  (pre.filter fun a => a.1 = j).length

/-- The factor of one attempt after the attempts `pre`. -/
noncomputable def fac (F : Finset (J × ℕ)) (r : State X Y n) (pre : List (Attempt rules))
    (a : Attempt rules) : ℝ :=
  if (a.1, tries pre a.1 + 1) ∈ F then (if a.2.isNone then 1 else 0)
  else match a.2 with
    | none => (rules a.1).pass (runState r pre)
    | some mark => (rules a.1).fail (runState r pre, mark)

/-- The forward density of the attempts `l` after the attempts `pre`. -/
noncomputable def wt (F : Finset (J × ℕ)) (r : State X Y n) (pre : List (Attempt rules)) :
    List (Attempt rules) → ℝ
  | [] => 1
  | a :: l => fac F r pre a * wt F r (pre ++ [a]) l

theorem prod_fac (F : Finset (J × ℕ)) (r : State X Y n) {m : ℕ} (att : Fin m → Attempt rules)
    (pre : List (Attempt rules)) :
    ∏ i : Fin m, fac F r (pre ++ (List.ofFn att).take i.val) (att i) =
      wt F r pre (List.ofFn att) := by
  induction m generalizing pre with
  | zero => simp [wt]
  | succ m ih =>
    rw [Fin.prod_univ_succ, List.ofFn_succ]
    simp only [Fin.val_zero, List.take_zero, List.append_nil, Fin.val_succ,
      List.take_succ_cons, wt]
    congr 1
    rw [← ih]
    exact Finset.prod_congr rfl fun i _ => by rw [List.append_assoc, List.singleton_append]

/-- Attempts that only succeed outside `S`. -/
def Passes (S : Finset J) (l : List (Attempt rules)) : Prop :=
  ∀ a ∈ l, a.1 ∉ S → a.2 = none

/-- The attempts at the labels of `S`. -/
def keep (S : Finset J) (l : List (Attempt rules)) : List (Attempt rules) :=
  l.filter fun a => decide (a.1 ∈ S)

theorem keep_cons_mem {S : Finset J} {a : Attempt rules} (ha : a.1 ∈ S)
    (l : List (Attempt rules)) : keep S (a :: l) = a :: keep S l := by
  simp [keep, ha]

theorem keep_cons_out {S : Finset J} {a : Attempt rules} (ha : a.1 ∉ S)
    (l : List (Attempt rules)) : keep S (a :: l) = keep S l := by
  simp [keep, ha]

theorem runState_keep {S : Finset J} {l : List (Attempt rules)} (h : Passes S l)
    (r : State X Y n) : runState r (keep S l) = runState r l := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    have hl : Passes S l := fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases ha : a.1 ∈ S
    · rw [keep_cons_mem ha, runState_cons, runState_cons, ih hl]
    · have h0 : attemptMap a r = r :=
        attemptMap_of_success (by simp [failureAt, h a List.mem_cons_self ha]) r
      rw [keep_cons_out ha, runState_cons, h0, ih hl]

theorem tries_keep {S : Finset J} {j : J} (hj : j ∈ S) (l : List (Attempt rules)) :
    tries (keep S l) j = tries l j := by
  unfold tries keep
  rw [List.filter_filter]
  refine congrArg List.length (List.filter_congr fun a _ => ?_)
  by_cases h : a.1 = j
  · simp [h, hj]
  · simp [h]

variable [Fintype J]

open Classical in
/-- With the labels outside `S` compelled to succeed, the density is that of the erased
word; a failure outside `S` has density zero. -/
theorem wt_erase (F : Finset (J × ℕ)) (S : Finset J) (r : State X Y n) {budget : ℕ}
    (pre l : List (Attempt rules)) (hpre : Passes S pre)
    (hlen : pre.length + l.length ≤ budget) :
    wt (F ∪ (Finset.univ \ S) ×ˢ Finset.range (budget + 1)) r pre l =
      if Passes S l then wt F r (keep S pre) (keep S l) else 0 := by
  induction l generalizing pre with
  | nil =>
    rw [ite_eq_left (show Passes S ([] : List (Attempt rules)) from
      fun a ha => absurd ha List.not_mem_nil)]
    rfl
  | cons a l ih =>
    rw [List.length_cons] at hlen
    have htries : tries pre a.1 ≤ pre.length := List.length_filter_le _ _
    have hcons : Passes S (a :: l) ↔ (a.1 ∉ S → a.2 = none) ∧ Passes S l :=
      List.forall_mem_cons
    have hlen' : (pre ++ [a]).length + l.length ≤ budget := by
      rw [List.length_append, List.length_singleton]
      omega
    by_cases ha : a.1 ∈ S
    · have hpre' : Passes S (pre ++ [a]) := by
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hpre b hb
        · rw [List.mem_singleton.1 hb]
          exact fun h => absurd ha h
      have hmem : (a.1, tries pre a.1 + 1) ∈
          F ∪ (Finset.univ \ S) ×ˢ Finset.range (budget + 1) ↔
          (a.1, tries (keep S pre) a.1 + 1) ∈ F := by
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_sdiff, tries_keep ha]
        exact ⟨fun h => h.resolve_right fun h => h.1.2 ha, Or.inl⟩
      have hfac : fac (F ∪ (Finset.univ \ S) ×ˢ Finset.range (budget + 1)) r pre a =
          fac F r (keep S pre) a := by
        unfold fac
        rw [runState_keep hpre]
        exact ite_congr (propext hmem) (fun _ => rfl) fun _ => rfl
      have hkeep : keep S (pre ++ [a]) = keep S pre ++ [a] := by
        simp [keep, List.filter_append, ha]
      have hkeepc : keep S (a :: l) = a :: keep S l := keep_cons_mem ha l
      have hiff : Passes S (a :: l) ↔ Passes S l :=
        hcons.trans (and_iff_right fun h => absurd ha h)
      change fac _ r pre a * wt _ r (pre ++ [a]) l = _
      rw [hfac, ih (pre ++ [a]) hpre' hlen', hkeep, hkeepc]
      by_cases hl : Passes S l
      · rw [ite_eq_left hl, ite_eq_left (hiff.2 hl)]
        rfl
      · rw [ite_eq_right hl, ite_eq_right (mt hiff.1 hl), mul_zero]
    · have hmem : (a.1, tries pre a.1 + 1) ∈
          F ∪ (Finset.univ \ S) ×ˢ Finset.range (budget + 1) := by
        refine Finset.mem_union_right _ (Finset.mem_product.2
          ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha⟩, Finset.mem_range.2 ?_⟩)
        change tries pre a.1 + 1 < budget + 1
        omega
      have hkeepc : keep S (a :: l) = keep S l := keep_cons_out ha l
      change fac _ r pre a * wt _ r (pre ++ [a]) l = _
      unfold fac
      rw [ite_eq_left hmem]
      cases ha2 : a.2 with
      | none =>
        have hpre' : Passes S (pre ++ [a]) := by
          intro b hb
          rcases List.mem_append.1 hb with hb | hb
          · exact hpre b hb
          · rw [List.mem_singleton.1 hb]
            exact fun _ => ha2
        have hkeep : keep S (pre ++ [a]) = keep S pre := by
          simp [keep, List.filter_append, ha]
        have hiff : Passes S (a :: l) ↔ Passes S l := hcons.trans (and_iff_right fun _ => ha2)
        rw [ih (pre ++ [a]) hpre' hlen', hkeep, hkeepc]
        simp only [Option.isNone_none, ite_true, one_mul]
        exact ite_congr (propext hiff.symm) (fun _ => rfl) fun _ => rfl
      | some mark =>
        have hn : ¬ Passes S (a :: l) := fun h => by
          have := h a List.mem_cons_self ha
          rw [ha2] at this
          exact Option.some_ne_none _ this
        rw [ite_eq_right hn]
        simp

omit [Fintype J] in
/-- A word of nonzero forward density is supported. -/
theorem supported_of_wt (hf : ∀ j x, 0 ≤ (rules j).fail x) (F : Finset (J × ℕ))
    (r : State X Y n) (pre l : List (Attempt rules)) (h : wt F r pre l ≠ 0) :
    SupportedWord (runState r pre) l := by
  induction l generalizing pre with
  | nil => intro k; exact k.elim0
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    have hrun : runState r (pre ++ [a]) = attemptMap a (runState r pre) :=
      runState_append_singleton _ _ _
    refine (supportedWord_cons _ _ _).2 ⟨?_, hrun ▸ ih _ h2⟩
    obtain ⟨j, m⟩ := a
    cases m with
    | none => trivial
    | some mark =>
      unfold fac at h1
      by_cases hF : (j, tries pre j + 1) ∈ F
      · rw [ite_eq_left hF] at h1
        exact absurd rfl h1
      rw [ite_eq_right hF] at h1
      refine subset_closure ?_
      change 0 < (rules j).fail (runState r pre, mark)
      exact lt_of_le_of_ne (hf j _) (Ne.symm h1)

end Densities

end SigmaModel.HistoryRestrictedRun
