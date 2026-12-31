module

public import SigmaModel.Defs.Hist.Hypotheses

/-!
# The inverse history of an active collection stays in the chart (P2:L1847–1857, L1878)

Needed for `HistoryRotation`: the energy is rotation invariant on the chart only, and the
weight of a collection reads the energy at its inverse history. A positive local weight puts
every failed mark of a word in the support, so descent keeps the inverse word in the chart;
compatible words move disjoint sites, so this persists along a collection.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryRotation

variable {X Y B J : Type} [DecidableEq B] {block : X → B} {obsBlock : Y → B} {n : ℕ}
  {rules : J → MoveRule X Y B block obsBlock n}

/-- The inverse of a list of attempts, the last attempt inverted first. -/
def back (l : List (Attempt rules)) (z : State X Y n) : State X Y n :=
  l.foldr (fun a z => (attemptMap a).symm z) z

@[simp] theorem back_nil (z : State X Y n) : back ([] : List (Attempt rules)) z = z := (rfl)

@[simp] theorem back_cons (a : Attempt rules) (l : List (Attempt rules)) (z : State X Y n) :
    back (a :: l) z = (attemptMap a).symm (back l z) := (rfl)

/-- Every failed mark of the list has positive density where the inverse list evaluates it. -/
def Pos (l : List (Attempt rules)) (r : State X Y n) : Prop :=
  ∀ k j (mark : (rules j).Mark) t, l.drop k = ⟨j, some mark⟩ :: t →
    0 < (rules j).fail (back (l.drop k) r, mark)

theorem back_mem {D : Set (State X Y n)}
    (hD : ∀ j (mark : (rules j).Mark) (r : State X Y n), 0 < (rules j).fail (r, mark) →
      (rules j).map mark r ∈ D → r ∈ D)
    {l : List (Attempt rules)} {z : State X Y n} (hz : z ∈ D) (hp : Pos l z) :
    back l z ∈ D := by
  induction l with
  | nil => simpa using hz
  | cons a t ih =>
    have ht : back t z ∈ D := ih fun k j mark s h => by
      simpa using hp (k + 1) j mark s (by simpa using h)
    obtain ⟨j, _ | mark⟩ := a
    · exact ht
    · have h0 := hp 0 j mark t (by simp)
      rw [List.drop_zero] at h0
      refine hD j mark _ h0 ?_
      have : (rules j).map mark (back (⟨j, some mark⟩ :: t) z) = back t z := by
        rw [back_cons]
        exact Equiv.apply_symm_apply ((rules j).map mark) _
      rwa [this]

/-- Agreement of two states on the sites of a set of blocks. -/
def AgreeOn (block : X → B) (obsBlock : Y → B) (S : Finset B) (r r' : State X Y n) : Prop :=
  (∀ x, block x ∈ S → r.1 x = r'.1 x) ∧ ∀ y, obsBlock y ∈ S → r.2 y = r'.2 y

section Local

variable {j : MoveRule X Y B block obsBlock n}

theorem symm_fixed_fine (hj : j.Local) (mark : j.Mark) (z : State X Y n) (x : X)
    (hx : block x ∉ j.moving) : ((j.map mark).symm z).1 x = z.1 x := by
  have h := hj.2.1 ((j.map mark).symm z) mark x hx
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem symm_fixed_obs (hj : j.Local) (mark : j.Mark) (z : State X Y n) (y : Y)
    (hy : obsBlock y ∉ j.moving) : ((j.map mark).symm z).2 y = z.2 y := by
  have h := hj.2.2.1 ((j.map mark).symm z) mark y hy
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The inverse of a local map preserves agreement on any set containing the patch. -/
theorem symm_agree (hj : j.Local) {S : Finset B} (hS : j.patch ⊆ S) (mark : j.Mark)
    {r r' : State X Y n} (h : AgreeOn block obsBlock S r r') :
    AgreeOn block obsBlock S ((j.map mark).symm r) ((j.map mark).symm r') := by
  classical
  set s := (j.map mark).symm r with hs
  set s' := (j.map mark).symm r' with hs'
  have hr : j.map mark s = r := Equiv.apply_symm_apply _ _
  have hr' : j.map mark s' = r' := Equiv.apply_symm_apply _ _
  let u : State X Y n := (fun x => if block x ∈ j.patch then s'.1 x else s.1 x,
    fun y => if obsBlock y ∈ j.patch then s'.2 y else s.2 y)
  have hu := hj.2.2.2 u s' (fun x hx => ite_eq_left hx) (fun y hy => ite_eq_left hy)
  have hmap : j.map mark u = r := by
    refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
    · by_cases hm : block x ∈ j.moving
      · rw [hu.2.2.1 mark x hm, hr']
        exact (h.1 x (hS (hj.1 hm))).symm
      · rw [hj.2.1 u mark x hm]
        by_cases hp : block x ∈ j.patch
        · rw [show u.1 x = s'.1 x from ite_eq_left hp, symm_fixed_fine hj mark r' x hm]
          exact (h.1 x (hS hp)).symm
        · rw [show u.1 x = s.1 x from ite_eq_right hp]
          exact symm_fixed_fine hj mark r x hm
    · by_cases hm : obsBlock y ∈ j.moving
      · rw [hu.2.2.2 mark y hm, hr']
        exact (h.2 y (hS (hj.1 hm))).symm
      · rw [hj.2.2.1 u mark y hm]
        by_cases hp : obsBlock y ∈ j.patch
        · rw [show u.2 y = s'.2 y from ite_eq_left hp, symm_fixed_obs hj mark r' y hm]
          exact (h.2 y (hS hp)).symm
        · rw [show u.2 y = s.2 y from ite_eq_right hp]
          exact symm_fixed_obs hj mark r y hm
  have hus : u = s := (j.map mark).injective (hmap.trans hr.symm)
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · by_cases hp : block x ∈ j.patch
    · rw [← hus]
      exact ite_eq_left hp
    · have hm : block x ∉ j.moving := fun hm => hp (hj.1 hm)
      rw [hs, hs', symm_fixed_fine hj mark r x hm, symm_fixed_fine hj mark r' x hm]
      exact h.1 x hx
  · by_cases hp : obsBlock y ∈ j.patch
    · rw [← hus]
      exact ite_eq_left hp
    · have hm : obsBlock y ∉ j.moving := fun hm => hp (hj.1 hm)
      rw [hs, hs', symm_fixed_obs hj mark r y hm, symm_fixed_obs hj mark r' y hm]
      exact h.2 y hy

end Local

theorem back_agree (hloc : ∀ j, (rules j).Local) {S : Finset B} {l : List (Attempt rules)}
    (hS : ∀ a ∈ l, (rules a.1).patch ⊆ S) {r r' : State X Y n}
    (h : AgreeOn block obsBlock S r r') :
    AgreeOn block obsBlock S (back l r) (back l r') := by
  induction l with
  | nil => simpa using h
  | cons a t ih =>
    have ht := ih fun b hb => hS b (List.mem_cons_of_mem _ hb)
    have ha := hS a List.mem_cons_self
    obtain ⟨j, _ | mark⟩ := a
    · exact ht
    · exact symm_agree (hloc j) ha mark ht

theorem pos_of_agree (hloc : ∀ j, (rules j).Local) {S : Finset B} {l : List (Attempt rules)}
    (hS : ∀ a ∈ l, (rules a.1).patch ⊆ S) {r r' : State X Y n}
    (h : AgreeOn block obsBlock S r r') (hp : Pos l r) : Pos l r' := by
  intro k j mark t hk
  have hsub : ∀ a ∈ l.drop k, (rules a.1).patch ⊆ S := fun a ha => hS a (List.mem_of_mem_drop ha)
  have hb := back_agree hloc hsub h
  have hj : (rules j).patch ⊆ S := hsub ⟨j, some mark⟩ (by rw [hk]; exact List.mem_cons_self)
  have he := ((hloc j).2.2.2 _ _ (fun x hx => hb.1 x (hj hx))
    (fun y hy => hb.2 y (hj hy))).2.1 mark
  rw [← he]
  exact hp k j mark t hk

theorem back_fixed (hloc : ∀ j, (rules j).Local) {S : Finset B} {l : List (Attempt rules)}
    (hS : ∀ a ∈ l, a.2.isSome = true → Disjoint S (rules a.1).moving) (z : State X Y n) :
    AgreeOn block obsBlock S z (back l z) := by
  induction l with
  | nil => exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  | cons a t ih =>
    have ht := ih fun b hb => hS b (List.mem_cons_of_mem _ hb)
    have ha := hS a List.mem_cons_self
    obtain ⟨j, _ | mark⟩ := a
    · exact ht
    · have hd := ha rfl
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · exact (ht.1 x hx).trans (symm_fixed_fine (hloc j) mark (back t z) x
          (Finset.disjoint_left.mp hd hx)).symm
      · exact (ht.2 y hy).trans (symm_fixed_obs (hloc j) mark (back t z) y
          (Finset.disjoint_left.mp hd hy)).symm

section Words

variable [Fintype J] [LinearOrder J] {budget : ℕ}

omit [Fintype J] [LinearOrder J] in
theorem undo_eq_back (g : Word rules (budget := budget)) (z : State X Y n) :
    g.undo z = back g.attempts z := by
  unfold Word.undo back
  rw [List.foldl_reverse]

private noncomputable def pendStep (s A : Finset J) (a : Attempt rules) : Finset J :=
  match a.2 with
  | none => A.erase a.1
  | some _ => A ∪ (neighbours rules a.1 ∩ s)

private theorem pending_eq (g : Word rules (budget := budget)) (k : ℕ) :
    g.pending k = (g.attempts.take k).foldl (pendStep (rules := rules) g.1.1) g.1.1 := by
  unfold Word.pending
  congr 1
  funext A a
  obtain ⟨j, _ | mark⟩ := a <;> (unfold pendStep; rfl)

private theorem foldl_pend_subset (s : Finset J) (l : List (Attempt rules)) (A : Finset J)
    (hA : A ⊆ s) : l.foldl (pendStep (rules := rules) s) A ⊆ s := by
  induction l generalizing A with
  | nil => exact hA
  | cons a t ih =>
    refine ih _ ?_
    obtain ⟨j, _ | mark⟩ := a
    · exact (Finset.erase_subset _ _).trans hA
    · exact Finset.union_subset hA Finset.inter_subset_right

private theorem foldl_pend_mem (s : Finset J) (l : List (Attempt rules)) (A : Finset J) (j : J)
    (hj : j ∈ A) (hl : ∀ a ∈ l, a.1 ≠ j) : j ∈ l.foldl (pendStep (rules := rules) s) A := by
  induction l generalizing A with
  | nil => exact hj
  | cons a t ih =>
    refine ih _ ?_ fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have ha := hl a List.mem_cons_self
    obtain ⟨i, _ | mark⟩ := a
    · exact Finset.mem_erase.mpr ⟨Ne.symm ha, hj⟩
    · exact Finset.mem_union_left _ hj

omit [Fintype J] [LinearOrder J] in
private theorem length_attempts (g : Word rules (budget := budget)) :
    g.attempts.length = g.1.2.1.val := by
  unfold Word.attempts
  exact List.length_ofFn

omit [Fintype J] [LinearOrder J] in
private theorem getElem_attempts (g : Word rules (budget := budget)) (k : ℕ)
    (h : k < g.attempts.length) :
    getElem g.attempts k h = g.attempt ⟨k, length_attempts g ▸ h⟩ := by
  unfold Word.attempts
  exact List.getElem_ofFn _

theorem attempt_label_mem {g : Word rules (budget := budget)} (hg : g.Valid)
    (i : Fin g.1.2.1.val) : (g.attempt i).1 ∈ g.1.1 := by
  have h := (hg.2.1 i).1
  rw [pending_eq] at h
  exact foldl_pend_subset _ _ _ (subset_refl _) h

theorem label_mem {g : Word rules (budget := budget)} (hg : g.Valid) {a : Attempt rules}
    (ha : a ∈ g.attempts) : a.1 ∈ g.1.1 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  rw [getElem_attempts]
  exact attempt_label_mem hg _

theorem failed_mem {g : Word rules (budget := budget)} (hg : g.Valid) {a : Attempt rules}
    (ha : a ∈ g.attempts) (hf : a.2.isSome = true) : a.1 ∈ g.1.failures := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  rw [getElem_attempts] at hf ⊢
  have h := (hg.2.1 ⟨k, length_attempts g ▸ hk⟩).2.1
  rw [hf] at h
  unfold Shape.failures
  exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩, rfl⟩

/-- A failed attempt is followed by a later attempt of the same label. -/
theorem failed_later {g : Word rules (budget := budget)} (hg : g.Valid)
    (i : Fin g.1.2.1.val) (hf : (g.attempt i).2.isSome = true) :
    ∃ k : Fin g.1.2.1.val, i < k ∧ (g.attempt k).1 = (g.attempt i).1 := by
  by_contra hcon
  have hmem := attempt_label_mem hg i
  set j := (g.attempt i).1 with hj
  have hi : i.val < g.attempts.length := by rw [length_attempts]; exact i.isLt
  have h1 : j ∈ g.pending (i.val + 1) := by
    rw [pending_eq, List.take_add_one, List.getElem?_eq_getElem hi, getElem_attempts,
      Option.toList_some, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Fin.eta]
    unfold pendStep
    obtain ⟨mark, hm⟩ := Option.isSome_iff_exists.mp hf
    rw [hm]
    refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, hmem⟩)
    unfold neighbours
    exact Finset.mem_insert_self _ _
  have h2 : j ∈ g.pending g.1.2.1.val := by
    have hsplit : g.attempts.take g.1.2.1.val =
        g.attempts.take (i.val + 1) ++ g.attempts.drop (i.val + 1) := by
      rw [List.take_append_drop, List.take_of_length_le (length_attempts g).le]
    rw [pending_eq, hsplit, List.foldl_append, ← pending_eq]
    refine foldl_pend_mem _ _ _ _ h1 fun a ha heq => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_drop, getElem_attempts] at heq
    have hlt : i.val + 1 + m < g.1.2.1.val := by
      rw [List.length_drop, length_attempts] at hm
      omega
    exact hcon ⟨⟨i.val + 1 + m, hlt⟩, Fin.lt_def.mpr (by simp only; omega), heq⟩
  rw [hg.2.2] at h2
  exact Finset.notMem_empty _ h2

/-- The sites of a history avoid the moved sites of every compatible history. -/
theorem disjoint_sites {g h : Word rules (budget := budget)} (hloc : ∀ j, (rules j).Local)
    (hg : g.1.1 = Hist.neighbourhood rules g.1.failures) (hc : g.compatible h) {j : J}
    (hj : j ∈ g.1.failures) : Disjoint h.sites (rules j).moving := by
  rw [Finset.disjoint_left]
  intro x hx hm
  unfold Word.sites at hx
  obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx
  refine Finset.disjoint_left.mp (show Disjoint g.1.1 h.1.1 from hc) ?_ hk
  rw [hg]
  unfold Hist.neighbourhood
  refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
  classical
  unfold neighbours
  refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
  unfold adjacent
  exact Finset.ne_empty_of_mem (Finset.mem_inter.mpr ⟨(hloc j).1 hm, hxk⟩)

theorem foldl_undo_mem {D : Set (State X Y n)}
    (hD : ∀ j (mark : (rules j).Mark) (r : State X Y n), 0 < (rules j).fail (r, mark) →
      (rules j).map mark r ∈ D → r ∈ D)
    (hloc : ∀ j, (rules j).Local) {l : List (Word rules (budget := budget))}
    (hc : l.Pairwise Word.compatible)
    (hh : ∀ g ∈ l, g.Valid ∧ g.1.1 = Hist.neighbourhood rules g.1.failures)
    {z : State X Y n} (hz : z ∈ D) (hp : ∀ g ∈ l, Pos g.attempts z) :
    l.foldl (fun z g => g.undo z) z ∈ D := by
  induction l generalizing z with
  | nil => exact hz
  | cons g t ih =>
    rw [List.pairwise_cons] at hc
    have hg := hh g List.mem_cons_self
    rw [List.foldl_cons]
    refine ih hc.2 (fun k hk => hh k (List.mem_cons_of_mem _ hk)) ?_ fun k hk => ?_
    · rw [undo_eq_back]
      exact back_mem hD hz (hp g List.mem_cons_self)
    · have hk' := hh k (List.mem_cons_of_mem _ hk)
      have hS : ∀ a ∈ k.attempts, (rules a.1).patch ⊆ k.sites := fun a ha => by
        unfold Word.sites
        exact Finset.subset_biUnion_of_mem (fun j => (rules j).patch) (label_mem hk'.1 ha)
      refine pos_of_agree hloc hS ?_ (hp k (List.mem_cons_of_mem _ hk))
      rw [undo_eq_back]
      exact back_fixed hloc (fun a ha hf =>
        disjoint_sites hloc hg.2 (hc.1 k hk) (failed_mem hg.1 ha hf)) z

theorem mem_memberList {γ : Collection rules budget} {g : Word rules (budget := budget)} :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  unfold memberList members
  simp only [List.mem_filterMap, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and,
    Sum.getRight?_eq_some_iff]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by rw [h]; rfl, h⟩⟩

theorem pairwise_memberList {cap : ℕ} {γ : Collection rules budget}
    (hγ : Collection.Valid cap γ) : (memberList γ).Pairwise Word.compatible := by
  unfold memberList
  refine List.Pairwise.filterMap _ (R := fun j k => j ≠ k) ?_ (Finset.sort_nodup _ _)
  intro j k hjk g hg h hh
  exact hγ.2 j k g h hjk (Sum.getRight?_eq_some_iff.mp hg) (Sum.getRight?_eq_some_iff.mp hh)

end Words

section Step

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

/-- The density of one attempt at the state before it. -/
@[expose] def dens (d : StepData X Y (Site R R) J n) (a : Attempt d.rules)
    (z : State X Y n) : ℝ :=
  match a with
  | ⟨j, none⟩ => (d.rules j).pass z
  | ⟨j, some mark⟩ => (d.rules j).fail (z, mark)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem attemptDensity_eq (g : d.Word) (r : State X Y n) (i : Fin g.1.2.1.val) :
    d.attemptDensity g r i = dens d (g.attempt i) (d.preTest g r i.val) := by
  unfold StepData.attemptDensity dens Word.attempt
  cases g.2.2 i <;> rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem preTest_eq_back (g : d.Word) (r : State X Y n) (i : ℕ) :
    d.preTest g r i = back (g.attempts.drop i) r := by
  unfold StepData.preTest back
  rw [List.foldl_reverse]

omit [DecidableEq X] [DecidableEq Y] in
/-- A nonzero product of the densities of the non-final attempts puts every failed mark in
the support. -/
theorem pos_of_prod {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hd : RuleProperties d C P c₀ cPath) {g : d.Word} (hg : g.Valid) {r : State X Y n}
    [DecidablePred (d.last g)]
    (h : (∏ i : Fin g.1.2.1.val, if d.last g i then 1 else d.attemptDensity g r i) ≠ 0) :
    Pos g.attempts r := by
  intro k j mark t hk
  have hlen : k < g.attempts.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (not_lt.mp hc)] at hk
    exact List.cons_ne_nil _ _ hk.symm
  have hget : getElem g.attempts k hlen = ⟨j, some mark⟩ := by
    rw [List.drop_eq_getElem_cons hlen] at hk
    exact (List.cons.inj hk).1
  rw [getElem_attempts] at hget
  set i : Fin g.1.2.1.val := ⟨k, length_attempts g ▸ hlen⟩ with hi
  have hlast : ¬d.last g i := by
    intro hl
    obtain ⟨m, hm, he⟩ := failed_later hg i (by rw [hget]; rfl)
    exact hl m hm he
  have hne := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
  rw [ite_eq_right hlast, attemptDensity_eq, hget, preTest_eq_back] at hne
  refine lt_of_le_of_ne ?_ (Ne.symm hne)
  exact (hd.normalized j).2.2.2.2.2.2.2.2.1 _

omit [DecidableEq X] [DecidableEq Y] in
theorem pos_of_localWeight {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hd : RuleProperties d C P c₀ cPath) {g : d.Word} (hg : g.Valid) {r : State X Y n}
    (h : 0 < d.localWeight g r) : Pos g.attempts r := by
  classical
  unfold StepData.localWeight at h
  exact pos_of_prod hd hg (right_ne_zero_of_mul (left_ne_zero_of_mul h.ne'))

omit [DecidableEq X] [DecidableEq Y] in
/-- The inverse history of an active collection stays in the chart. -/
theorem undo_mem_chart {C : ℝ} {P : ℕ} {c₀ cPath : ℝ} (hd : RuleProperties d C P c₀ cPath)
    {E : Set d.Word} {r : State X Y n} {γ : d.Collection} (h : d.active E r γ) :
    Collection.undo γ r ∈ d.chart := by
  obtain ⟨hr, hγ, hw⟩ := h
  have hhist : ∀ g ∈ memberList γ, g.IsHistory d.cap := fun g hg => by
    obtain ⟨j, hj⟩ := mem_memberList.mp hg
    exact (hγ.1 j g hj).1
  unfold Collection.undo
  refine foldl_undo_mem (fun j mark z hz hm => ?_) hd.locality (pairwise_memberList hγ)
    (fun g hg => ⟨(hhist g hg).1, (hhist g hg).2.2.1⟩) hr
    fun g hg => pos_of_localWeight hd (hhist g hg).1 (hw g hg).2
  exact (hd.descent j mark z (subset_closure hz) (Or.inr hm)).1

end Step

end SigmaModel.HistoryRotation
