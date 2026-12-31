module

public import SigmaModel.Proofs.Hist.Reconstruction.Pieces
public import SigmaModel.Statements.Hist.Law

/-!
# `HistorySupportedReconstruction` (P2:L1857, L3827)

An active collection at an output state is reconstructed by a supported full run. The run
is the interleaving by priority of the histories of the collection and of one success at
each remaining label. Its failures have disjoint patches between histories, so it is
supported from the state undone by the collection; the count of failures on an incoming
word (`RuleProperties.runCount`) then bounds the failures at each block and the length.
-/

@[expose] public section

namespace SigmaModel.HistorySupportedReconstruction

open Compact Hist MoveEndCounts

variable {X Y J : Type} [Fintype J] [LinearOrder J] {R n : ℕ}
  {d : StepData X Y (Site R R) J n}

omit [Fintype J] [LinearOrder J] in
theorem agree_of_agreeOn {A : Finset (Site R R)} {r r' : State X Y n}
    (h : AgreeOn d.block d.obsBlock (A : Set (Site R R)) r r') : d.Agree A r r' := by
  intro z hz
  cases z with
  | inl x => exact h.1 x hz
  | inr y => exact h.2 y hz

/-- The blocks on the patches of the failures of a word. -/
def region (d : StepData X Y (Site R R) J n) (g : d.Word) : Set (Site R R) :=
  {b | ∃ a ∈ g.attempts, a.2.isSome = true ∧ b ∈ (d.rules a.1).patch}

/-- A failure in a valid word is not the last attempt at its label. -/
theorem exists_later {g : d.Word} (hg : g.Valid) (i : Fin g.1.2.1.val)
    (hi : (g.attempt i).2.isSome = true) : ¬ d.last g i := by
  intro hlast
  obtain ⟨-, -, hs⟩ := (valid_iff g).1 hg
  have hlen : (g.attempts.map tag).length = g.1.2.1.val := by
    rw [List.length_map, length_attempts]
  have hi' : i.val < (g.attempts.map tag).length := hlen.symm ▸ i.isLt
  have htag : getElem (g.attempts.map tag) i.val hi' = tag (g.attempt i) := by
    simp [Hist.Word.attempts]
  have hcl : ∀ a ∈ g.attempts.map tag, a.2 = true →
      neighbours d.rules a.1 ∩ g.1.1 ⊆ g.1.1 := fun _ _ _ => Finset.inter_subset_right
  have hmem : (g.attempt i).1 ∈ g.1.1 := by
    have h := sched_label_mem hs subset_rfl hcl _ (List.getElem_mem hi')
    rwa [htag] at h
  rw [← List.take_append_drop (i.val + 1) (g.attempts.map tag)] at hs
  have hdrop := sched_drop hs
  have hpending : (g.attempt i).1 ∈ ((g.attempts.map tag).take (i.val + 1)).foldl
      (step fun j => neighbours d.rules j ∩ g.1.1) g.1.1 := by
    rw [← List.take_append_getElem hi', List.foldl_append, htag]
    simp only [List.foldl_cons, List.foldl_nil, step, tag, hi, ite_true]
    exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨self_mem_neighbours _, hmem⟩)
  obtain ⟨b, hb, hbj⟩ := sched_mem hdrop hpending
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hb
  rw [List.getElem_drop] at hbj
  have hm' : i.val + 1 + m < g.1.2.1.val := by
    rw [List.length_drop, hlen] at hm
    omega
  refine hlast ⟨i.val + 1 + m, hm'⟩ (Fin.lt_def.2 (by change i.val < i.val + 1 + m; omega)) ?_
  simpa [Hist.Word.attempts, tag] using hbj

/-! ### The collection -/

theorem mem_memberList {γ : d.Collection} {g : d.Word} :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  unfold memberList members
  simp only [List.mem_filterMap, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and,
    Sum.getRight?_eq_some_iff]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by rw [h]; rfl, h⟩⟩

theorem pairwise_memberList {γ : d.Collection} (hγ : Collection.Valid d.cap γ) :
    (memberList γ).Pairwise fun g h => g.compatible h := by
  unfold memberList
  rw [List.pairwise_filterMap]
  refine ((members γ).sort_nodup (· ≤ ·)).imp fun {j k} hjk g hg h hh => ?_
  exact hγ.2 j k g h hjk (Sum.getRight?_eq_some_iff.1 hg) (Sum.getRight?_eq_some_iff.1 hh)

/-- The states after undoing a list of words in order. -/
def undoList (d : StepData X Y (Site R R) J n) (l : List d.Word) (r : State X Y n) :
    State X Y n :=
  l.foldl (fun z g => runBack g.attempts z) r

theorem undo_eq (γ : d.Collection) (r : State X Y n) :
    Collection.undo γ r = undoList d (memberList γ) r := rfl

omit [Fintype J] [LinearOrder J] in
theorem undoList_agree_off (hl : ∀ j, (d.rules j).Local) (l : List d.Word)
    {A : Set (Site R R)} (hA : ∀ g ∈ l, ∀ a ∈ g.attempts, a.2.isSome = true →
      ∀ b ∈ (d.rules a.1).moving, b ∉ A) (r : State X Y n) :
    AgreeOn d.block d.obsBlock A (undoList d l r) r := by
  induction l generalizing r with
  | nil => exact AgreeOn.refl _ _
  | cons g l ih =>
    change AgreeOn d.block d.obsBlock A (undoList d l (runBack g.attempts r)) r
    exact (ih (fun k hk => hA k (List.mem_cons_of_mem _ hk)) _).trans
      (runBack_agree_off hl _ (hA g List.mem_cons_self) r)

/-- Failures of compatible histories have disjoint patches. -/
def Separate (d : StepData X Y (Site R R) J n) (g k : d.Word) : Prop :=
  ∀ a ∈ g.attempts, a.2.isSome = true → ∀ c ∈ k.attempts, c.2.isSome = true →
    Disjoint (d.rules a.1).patch (d.rules c.1).patch

omit [Fintype J] [LinearOrder J] in
/-- On the region of one member, undoing the collection is undoing that member. -/
theorem undoList_agree_member (hl : ∀ j, (d.rules j).Local) {l : List d.Word}
    (hsep : l.Pairwise (Separate d)) {g : d.Word} (hg : g ∈ l) (r : State X Y n) :
    AgreeOn d.block d.obsBlock (region d g) (undoList d l r) (runBack g.attempts r) := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.1 hg
  rw [List.pairwise_append, List.pairwise_cons] at hsep
  have happ : undoList d (s ++ g :: t) r =
      undoList d t (runBack g.attempts (undoList d s r)) := by
    simp only [undoList, List.foldl_append, List.foldl_cons]
  rw [happ]
  have hs : AgreeOn d.block d.obsBlock (region d g) (undoList d s r) r := by
    refine undoList_agree_off hl s (fun k hk a ha has b hb hbr => ?_) r
    obtain ⟨c, hc, hcs, hbc⟩ := hbr
    exact Finset.disjoint_left.1 (hsep.2.2 k hk g List.mem_cons_self a ha has c hc hcs)
      ((hl a.1).1 hb) hbc
  have ht : ∀ y, AgreeOn d.block d.obsBlock (region d g) (undoList d t y) y := by
    intro y
    refine undoList_agree_off hl t (fun k hk a ha has b hb hbr => ?_) y
    obtain ⟨c, hc, hcs, hbc⟩ := hbr
    exact Finset.disjoint_left.1 (hsep.2.1.1 k hk c hc hcs a ha has) hbc ((hl a.1).1 hb)
  exact (ht _).trans (runBack_agree hl _ (A := region d g)
    (fun a ha has _ hb => ⟨a, ha, has, hb⟩) hs)

/-! ### Histories as pieces -/

/-- The labels and attempts of a word. -/
def piece (g : d.Word) : Finset J × List (Attempt d.rules) := (g.1.1, g.attempts)

theorem history_flags {g : d.Word} (hg : g.IsHistory d.cap) : Flags g :=
  ((valid_iff g).1 hg.1).2.1

theorem history_closed {g : d.Word} (hg : g.IsHistory d.cap) {a : Attempt d.rules}
    (ha : a ∈ g.attempts) (has : a.2.isSome = true) : neighbours d.rules a.1 ⊆ g.1.1 := by
  have h1 : a.1 ∈ g.1.failures := (mem_failures (history_flags hg) _).2 ⟨a, ha, rfl, has⟩
  conv_rhs => rw [hg.2.2.1]
  intro k hk
  exact Finset.mem_biUnion.2 ⟨a.1, h1, hk⟩

theorem history_good {g : d.Word} (hg : g.IsHistory d.cap) {p : J → ℝ}
    (hp : ∀ j ∈ g.1.1, g.priority j = p j) : Good d.rules p (piece g) := by
  refine ⟨?_, fun a ha has => history_closed hg ha has⟩
  have hs := ((valid_iff g).1 hg.1).2.2
  have hcl : ∀ a ∈ g.attempts.map tag, a.2 = true → neighbours d.rules a.1 ⊆ g.1.1 := by
    intro a ha ha2
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    exact history_closed hg hc ha2
  have hs' := (sched_congr_nb (nb' := neighbours d.rules) fun a ha ha2 =>
    Finset.inter_eq_left.2 (hcl a ha ha2)).1 hs
  exact sched_congr_p hp subset_rfl hcl hs'

/-- One success at a label. -/
def single (d : StepData X Y (Site R R) J n) (k : J) : Finset J × List (Attempt d.rules) :=
  ({k}, [⟨k, none⟩])

theorem single_good (p : J → ℝ) (k : J) : Good d.rules p (single d k) := by
  refine ⟨⟨Finset.mem_singleton_self k, fun j hj => ?_, ?_⟩, fun a ha has => ?_⟩
  · rw [Finset.mem_singleton.1 hj]
    exact le_rfl
  · change step _ {k} (k, false) = ∅
    simp [step]
  · rw [List.mem_singleton.1 ha] at has
    exact Bool.noConfusion has

/-! ### The full run -/

/-- The label sets of the members, then the remaining labels, each with one success. -/
noncomputable def pieces (d : StepData X Y (Site R R) J n) (l : List d.Word) :
    List (Finset J × List (Attempt d.rules)) :=
  l.map piece ++ (Finset.univ \ support (l.map piece)).toList.map (single d)

theorem pieces_apart {l : List d.Word} (hc : l.Pairwise fun g k => g.compatible k) :
    (pieces d l).Pairwise Apart := by
  refine List.pairwise_append.2 ⟨List.pairwise_map.2 hc, List.pairwise_map.2 ?_, ?_⟩
  · exact (Finset.nodup_toList _).imp fun h => Finset.disjoint_singleton.2 h
  · intro u hu v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
    rw [Finset.mem_toList, Finset.mem_sdiff] at hk
    exact Finset.disjoint_singleton_right.2 fun h => hk.2 (mem_support.2 ⟨u, hu, h⟩)

theorem support_pieces (l : List d.Word) : support (pieces d l) = Finset.univ := by
  refine Finset.eq_univ_of_forall fun j => mem_support.2 ?_
  by_cases h : j ∈ support (l.map piece)
  · obtain ⟨u, hu, hj⟩ := mem_support.1 h
    exact ⟨u, List.mem_append_left _ hu, hj⟩
  · refine ⟨single d j, List.mem_append_right _ (List.mem_map_of_mem ?_),
      Finset.mem_singleton_self j⟩
    rw [Finset.mem_toList, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ j, h⟩

/-- The interleaved run returns the state from which the members were undone. -/
theorem run_merged (hl : ∀ j, (d.rules j).Local) {p : J → ℝ} (l : List d.Word)
    (rest : List (Finset J × List (Attempt d.rules)))
    (hrest : ∀ u ∈ rest, ∀ a ∈ u.2, a.2 = none) (ha : (l.map piece ++ rest).Pairwise Apart)
    (hg : ∀ u ∈ l.map piece ++ rest, Good d.rules p u) (r : State X Y n) :
    runState (undoList d l r) (merged p (l.map piece ++ rest)) = r := by
  induction l generalizing r with
  | nil =>
    refine runState_success _ (fun a ha => ?_) _
    obtain ⟨u, hu, hau⟩ := mem_merged.1 ha
    exact hrest u hu a hau
  | cons g l ih =>
    rw [List.map_cons, List.cons_append] at ha hg ⊢
    rw [List.pairwise_cons] at ha
    have hg' : ∀ u ∈ l.map piece ++ rest, Good d.rules p u :=
      fun u hu => hg u (List.mem_cons_of_mem _ hu)
    change runState (undoList d l (runBack g.attempts r))
      (g.attempts.merge (merged p (l.map piece ++ rest)) (leAtt p)) = r
    rw [runState_merge hl, ih ha.2 hg', runState_runBack]
    intro a haa b hb
    obtain ⟨u, hu, hbu⟩ := mem_merged.1 hb
    exact indep_of_apart (hg _ List.mem_cons_self) (hg' u hu) (ha.1 u hu) haa hbu

/-! ### The statement -/

theorem separate_memberList {γ : d.Collection} {p : J → ℝ} (hγ : Collection.Valid d.cap γ)
    (hg : ∀ g ∈ memberList γ, Good d.rules p (piece g)) :
    (memberList γ).Pairwise (Separate d) := by
  refine (pairwise_memberList hγ).imp_of_mem fun hgm hkm hgk a ha has c hc hcs => ?_
  exact indep_of_apart (hg _ hgm) (hg _ hkm) hgk ha hc has hcs

/-- The priorities of the members, zero on the remaining labels. -/
noncomputable def priorities (l : List d.Word) (j : J) : ℝ := by
  classical
  exact if h : ∃ g ∈ l, j ∈ g.1.1 then h.choose.priority j else 0

omit [Fintype J] in
theorem priorities_eq {l : List d.Word} (hc : l.Pairwise fun g k => g.compatible k)
    {g : d.Word} (hg : g ∈ l) {j : J} (hj : j ∈ g.1.1) : priorities l j = g.priority j := by
  classical
  have hex : ∃ k ∈ l, j ∈ k.1.1 := ⟨g, hg, hj⟩
  unfold priorities
  rw [dite_eq_left hex]
  have hsym : Std.Symm fun g k : d.Word => g.compatible k := ⟨fun _ _ h => Disjoint.symm h⟩
  by_cases he : hex.choose = g
  · rw [he]
  exact absurd hj (Finset.disjoint_left.1
    (hc.forall hex.choose_spec.1 hg he) hex.choose_spec.2)

/-! ### Positivity and support -/

section Rules

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] {C : ℝ} {P : ℕ}
  {c₀ cPath : ℝ} {γ : d.Collection} {r : State X Y n}

omit [DecidableEq X] [DecidableEq Y] in
/-- A word of positive weight is supported from its undone state, and its cutoffs are
positive there. -/
theorem history_supported (h : RuleProperties d C P c₀ cPath) {g : d.Word} (hg : g.Valid)
    {r : State X Y n} (hw : 0 < d.localWeight g r) :
    SupportedWord (runBack g.attempts r) g.attempts ∧
      ∀ z ∈ d.cutoffsFor g, 0 < d.cutoff z (runBack g.attempts r) := by
  classical
  unfold StepData.localWeight at hw
  have hne := hw.ne'
  rw [mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.prod_ne_zero_iff] at hne
  obtain ⟨⟨-, hdens⟩, hcut⟩ := hne
  refine ⟨fun k => ?_, fun z hz => lt_of_le_of_ne ((h.cutoff z).2.2 _).1 (hcut z hz).symm⟩
  have hk : k.val < g.1.2.1.val := (length_attempts g) ▸ k.isLt
  have hstate : runState (runBack g.attempts r) (g.attempts.take k.val) =
      d.preTest g r k.val := by
    have hsplit : runBack g.attempts r =
        runBack (g.attempts.take k.val) (runBack (g.attempts.drop k.val) r) := by
      rw [← runBack_append, List.take_append_drop]
    rw [hsplit, runState_runBack]
    rfl
  have hget : getElem g.attempts k.val k.isLt = g.attempt ⟨k.val, hk⟩ := by
    simp [Hist.Word.attempts]
  change Supported (getElem g.attempts k.val k.isLt)
    (runState (runBack g.attempts r) (g.attempts.take k.val))
  rw [hstate, hget]
  have hd := hdens ⟨k.val, hk⟩ (Finset.mem_univ _)
  have hlater := exists_later hg ⟨k.val, hk⟩
  unfold StepData.attemptDensity at hd
  unfold Supported
  generalize hmark : (g.attempt ⟨k.val, hk⟩).2 = m at hd ⊢
  cases m with
  | none => trivial
  | some mark =>
    rw [ite_eq_right (hlater (by rw [hmark]; rfl))] at hd
    have h0 := (h.normalized (g.attempt ⟨k.val, hk⟩).1).2.2.2.2.2.2.2.2.1
      (d.preTest g r k.val, mark)
    exact subset_closure (lt_of_le_of_ne h0 (Ne.symm hd))

omit [DecidableEq X] [DecidableEq Y] in
/-- A supported word ending in the chart starts in the chart. -/
theorem chart_of_supported (h : RuleProperties d C P c₀ cPath)
    (l : List (Attempt d.rules)) {r : State X Y n} (hs : SupportedWord r l)
    (hr : runState r l ∈ d.chart) : r ∈ d.chart := by
  induction l generalizing r with
  | nil => exact hr
  | cons a l ih =>
    rw [supportedWord_cons] at hs
    rw [runState_cons] at hr
    have h1 := ih hs.2 hr
    obtain ⟨j, m⟩ := a
    cases m with
    | none => exact h1
    | some m => exact (h.descent j m r hs.1 (Or.inr h1)).1

theorem undo_agree_cutoff (h : RuleProperties d C P c₀ cPath) (hr : r ∈ d.output)
    (hsep : (memberList γ).Pairwise (Separate d))
    (hflags : ∀ g ∈ memberList γ, Flags g)
    (hpos : ∀ g ∈ memberList γ, ∀ z ∈ d.cutoffsFor g,
      0 < d.cutoff z (runBack g.attempts r)) (z : X ⊕ Y) :
    0 < d.cutoff z (Collection.undo γ r) := by
  classical
  rw [undo_eq]
  by_cases hz : ∃ g ∈ memberList γ, z ∈ d.cutoffsFor g
  · obtain ⟨g, hg, hzg⟩ := hz
    have hsub : (d.cutoffPatch z : Set (Site R R)) ⊆ region d g := by
      obtain ⟨b, hb⟩ := (Finset.mem_filter.1 hzg).2
      rw [Finset.mem_inter] at hb
      obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.1 hb.2
      obtain ⟨a, ha, rfl, has⟩ := (mem_failures (hflags g hg) _).1 hj
      intro c hc
      exact ⟨a, ha, has, h.cutoffPatch z a.1 ⟨b, Finset.mem_inter.2 ⟨hb.1, hbj⟩⟩ hc⟩
    rw [h.cutoffLocal z _ _ (agree_of_agreeOn
      ((undoList_agree_member h.locality hsep hg r).mono hsub))]
    exact hpos g hg z hzg
  · have hag : AgreeOn d.block d.obsBlock (d.cutoffPatch z : Set (Site R R))
        (undoList d (memberList γ) r) r := by
      refine undoList_agree_off h.locality _ (fun g hg a ha has b hb hbz => ?_) r
      refine hz ⟨g, hg, Finset.mem_filter.2 ⟨Finset.mem_univ _, b,
        Finset.mem_inter.2 ⟨hbz, ?_⟩⟩⟩
      exact Finset.mem_biUnion.2
        ⟨a.1, (mem_failures (hflags g hg) _).2 ⟨a, ha, rfl, has⟩, hb⟩
    rw [h.cutoffLocal z _ _ (agree_of_agreeOn hag), h.outputCutoffs r hr z]
    exact one_pos

/-- The full run of an active collection: supported, returning the output state, and
within the count of the incoming words. -/
theorem exists_run (h : RuleProperties d C P c₀ cPath) (hr : r ∈ d.output)
    (hγ : d.active ∅ r γ) :
    ∃ p : J → ℝ, (∀ g ∈ memberList γ, ∀ j ∈ g.1.1, p j = g.priority j) ∧
      (∀ j, 0 ≤ p j ∧ p j ≤ 1) ∧
      ∃ M : List (Attempt d.rules), M = merged p (pieces d (memberList γ)) ∧
        Sched (neighbours d.rules) p Finset.univ (M.map tag) ∧
        (∀ g ∈ memberList γ, M.filter (fun a => decide (a.1 ∈ g.1.1)) = g.attempts) ∧
        runState (Collection.undo γ r) M = r ∧ SupportedWord (Collection.undo γ r) M ∧
        ∀ x, ((M.filter fun a => a.2.isSome && x ∈ (d.rules a.1).moving).length : ℝ) ≤ C := by
  classical
  obtain ⟨hchart, hvalid, hmem⟩ := hγ
  have hhist : ∀ g ∈ memberList γ, g.IsHistory d.cap := by
    intro g hg
    obtain ⟨j, hj⟩ := mem_memberList.1 hg
    exact (hvalid.1 j g hj).1
  have hc := pairwise_memberList hvalid
  set p := priorities (memberList γ) with hp
  have hpg : ∀ g ∈ memberList γ, ∀ j ∈ g.1.1, p j = g.priority j :=
    fun g hg j hj => priorities_eq hc hg hj
  have hp01 : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := by
    intro j
    by_cases hj : ∃ g ∈ memberList γ, j ∈ g.1.1
    · obtain ⟨g, hg, hjg⟩ := hj
      rw [hpg g hg j hjg]
      exact ((valid_iff g).1 (hhist g hg).1).1 j hjg
    · have h0 : p j = 0 := dite_eq_right hj
      rw [h0]
      exact ⟨le_rfl, zero_le_one⟩
  have hgood : ∀ g ∈ memberList γ, Good d.rules p (piece g) :=
    fun g hg => history_good (hhist g hg) fun j hj => (hpg g hg j hj).symm
  have hall : ∀ u ∈ pieces d (memberList γ), Good d.rules p u := by
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hu
      exact hgood g hg
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hu
      exact single_good p k
  have hapart : (pieces d (memberList γ)).Pairwise Apart := pieces_apart hc
  have hsep := separate_memberList hvalid hgood
  have hsup : ∀ g ∈ memberList γ, SupportedWord (runBack g.attempts r) g.attempts ∧
      ∀ z ∈ d.cutoffsFor g, 0 < d.cutoff z (runBack g.attempts r) :=
    fun g hg => history_supported h (hhist g hg).1 (hmem g hg).2
  set r₀ := Collection.undo γ r with hr₀
  set M := merged p (pieces d (memberList γ)) with hM
  have hrun : runState r₀ M = r := by
    refine run_merged h.locality (memberList γ) _ (fun u hu a ha => ?_) hapart hall r
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hu
    rw [List.mem_singleton.1 ha]
  have hM_sup : SupportedWord r₀ M := by
    refine supportedWord_merged h.locality hapart hall fun u hu => ?_
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hu
      refine supportedWord_agree h.locality _ (A := region d g)
        (fun a ha has b hb => ⟨a, ha, has, hb⟩) ?_ (hsup g hg).1
      exact (undoList_agree_member h.locality hsep hg r).symm
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hu
      exact (supportedWord_cons _ _ _).2 ⟨trivial, fun i => i.elim0⟩
  have hin : r₀ ∈ d.inputSupport := by
    have hch : r₀ ∈ d.chart := chart_of_supported h M hM_sup (hrun.symm ▸ hchart)
    refine subset_closure (show 0 < d.inWeight r₀ from ?_)
    unfold StepData.inWeight
    rw [ite_eq_left hch]
    refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun z _ => ?_)
    exact undo_agree_cutoff h hr hsep (fun g hg => history_flags (hhist g hg))
      (fun g hg => (hsup g hg).2) z
  refine ⟨p, hpg, hp01, M, rfl, ?_, fun g hg => ?_, hrun, hM_sup,
    (h.runCount r₀ hin M hM_sup).2⟩
  · have h1 := (good_merged hapart hall).1
    rwa [support_pieces] at h1
  · exact filter_merged hapart hall (piece g)
      (List.mem_append_left _ (List.mem_map_of_mem hg))

end Rules

end SigmaModel.HistorySupportedReconstruction
