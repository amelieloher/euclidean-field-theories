module

public import SigmaModel.Proofs.Hist.InverseSupport.Maps

/-!
# One history for `HistoryInverseSupport` (P2:L1827–1857)

The inverse word of a history moves only the patches of its failing labels, its
local weight reads only the patches of its labels, and on the closed support of
the weight the inverse word is supported.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryInverseSupport

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-! ### The pending rule -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem pending_subset (g : d.Word) (k : ℕ) : g.pending k ⊆ g.1.1 := by
  unfold Word.pending
  refine List.foldlRecOn (motive := fun A => A ⊆ g.1.1) _ _ Finset.Subset.rfl ?_
  intro A hA a _
  obtain ⟨j, o⟩ := a
  cases o with
  | none => exact (Finset.erase_subset _ _).trans hA
  | some _ => exact Finset.union_subset hA Finset.inter_subset_right

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem length_attempts (g : d.Word) : g.attempts.length = g.1.2.1.val := by
  simp [Word.attempts]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem pending_succ (g : d.Word) (m : ℕ) (hm : m < g.1.2.1.val) :
    g.pending (m + 1) =
      match (g.attempt ⟨m, hm⟩).2 with
      | none => (g.pending m).erase (g.attempt ⟨m, hm⟩).1
      | some _ => g.pending m ∪ (neighbours d.rules (g.attempt ⟨m, hm⟩).1 ∩ g.1.1) := by
  have h : m < g.attempts.length := by rwa [length_attempts]
  have hget : getElem g.attempts m h = g.attempt ⟨m, hm⟩ := by
    simp [Word.attempts]
  unfold Word.pending
  rw [List.take_succ_eq_append_getElem h, List.foldl_append, hget, List.foldl_cons,
    List.foldl_nil]
  cases (g.attempt ⟨m, hm⟩).2 <;> rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem label_mem (g : d.Word) (hg : g.Valid) (a : Attempt d.rules) (ha : a ∈ g.attempts) :
    a.1 ∈ g.1.1 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  exact pending_subset g _ (hg.2.1 i).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem failure_mem (g : d.Word) (hg : g.Valid) (a : Attempt d.rules) (ha : a ∈ g.attempts)
    (hs : a.2.isSome) : a.1 ∈ g.1.failures := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  rw [← (hg.2.1 i).2.1]
  exact hs

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem failures_subset (g : d.Word) (hg : g.Valid) : g.1.failures ⊆ g.1.1 := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hj
  exact label_mem g hg (g.attempt i) (List.mem_ofFn.2 ⟨i, rfl⟩)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem count_eq (g : d.Word) (hg : g.Valid) :
    (g.attempts.countP fun a => a.2.isSome) = g.1.count := by
  have h : ∀ i, (g.attempt i).2.isSome = (g.1.2.2 i).2 := fun i => (hg.2.1 i).2.1
  rw [Word.attempts, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  change _ = (Finset.univ.filter fun i => (g.1.2.2 i).2 = true).card
  rw [Fin.univ_def]
  change _ = ((List.finRange g.1.2.1.val).filter fun i => decide ((g.1.2.2 i).2 = true)).length
  congr 1
  refine List.filter_congr fun i _ => ?_
  simp [h i]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A failure restores its own label, so it is not the last attempt there. -/
theorem not_last (g : d.Word) (hg : g.Valid) (i : Fin g.1.2.1.val)
    (hi : (g.attempt i).2.isSome) : ¬ d.last g i := by
  intro hlast
  have hj : (g.attempt i).1 ∈ g.1.1 :=
    label_mem g hg (g.attempt i) (List.mem_ofFn.2 ⟨i, rfl⟩)
  have key : ∀ m, i.val + 1 ≤ m → m ≤ g.1.2.1.val → (g.attempt i).1 ∈ g.pending m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      rw [pending_succ g i.val i.isLt]
      obtain ⟨mark, hmark⟩ := Option.isSome_iff_exists.1 hi
      simp only [Fin.eta, hmark]
      refine Finset.mem_union_right _ (Finset.mem_inter.2 ⟨?_, hj⟩)
      unfold neighbours
      exact Finset.mem_insert_self _ _
    | succ m hm ih =>
      intro hm'
      have hlt : m < g.1.2.1.val := hm'
      have hne : (g.attempt ⟨m, hlt⟩).1 ≠ (g.attempt i).1 :=
        hlast ⟨m, hlt⟩ (Fin.lt_def.2 hm)
      have hmem := ih hlt.le
      rw [pending_succ g m hlt]
      split
      · exact Finset.mem_erase.2 ⟨hne.symm, hmem⟩
      · exact Finset.mem_union_left _ hmem
  have h := key g.1.2.1.val i.isLt le_rfl
  rw [hg.2.2] at h
  exact Finset.notMem_empty _ h

/-! ### Sites -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem moving_subset (g : d.Word) (hg : g.Valid) (a : Attempt d.rules) (ha : a ∈ g.attempts)
    (hs : a.2.isSome) : (d.rules a.1).moving ⊆ g.moving := fun _ hx =>
  Finset.mem_biUnion.2 ⟨a.1, failure_mem g hg a ha hs, hx⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem patch_subset (g : d.Word) (hg : g.Valid) (a : Attempt d.rules) (ha : a ∈ g.attempts) :
    (d.rules a.1).patch ⊆ g.sites := fun _ hx =>
  Finset.mem_biUnion.2 ⟨a.1, label_mem g hg a ha, hx⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The moves of one history miss every patch tested by a compatible one. -/
theorem moving_disjoint_sites (hl : ∀ j, (d.rules j).Local) (g h : d.Word)
    (hg : g.IsHistory d.cap) (hc : g.compatible h) : Disjoint g.moving h.sites := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.1 hx'
  have hkg : k ∈ g.1.1 := by
    rw [hg.2.2.1]
    refine Finset.mem_biUnion.2 ⟨j, hj, ?_⟩
    unfold neighbours
    refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    exact Finset.ne_empty_of_mem (Finset.mem_inter.2 ⟨(hl j).1 hxj, hxk⟩)
  exact Finset.disjoint_left.1 hc hkg hk

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem compatible_symm (g h : d.Word) (hc : g.compatible h) : h.compatible g :=
  Disjoint.symm hc

omit [DecidableEq X] [DecidableEq Y] in
theorem cutoffPatch_subset (hp : RuleProperties d C P c₀ cPath) (g : d.Word) (hg : g.Valid)
    (z : X ⊕ Y) (hz : z ∈ d.cutoffsFor g) : d.cutoffPatch z ⊆ g.sites := by
  obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hz).2
  obtain ⟨hxz, hxg⟩ := Finset.mem_inter.1 hx
  obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.1 hxg
  have h := hp.cutoffPatch z k ⟨x, Finset.mem_inter.2 ⟨hxz, hxk⟩⟩
  exact fun y hy => Finset.mem_biUnion.2 ⟨k, failures_subset g hg hk, h hy⟩

/-! ### The inverse word -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem undo_eq (g : d.Word) (r : State X Y n) : g.undo r = unrun g.attempts r :=
  unrun_eq_foldl_reverse _ _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem preTest_eq (g : d.Word) (r : State X Y n) (i : ℕ) :
    d.preTest g r i = unrun (g.attempts.drop i) r :=
  unrun_eq_foldl_reverse _ _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem runState_undo (g : d.Word) (r : State X Y n) :
    runState (g.undo r) g.attempts = r := by
  rw [undo_eq, runState_unrun]

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem continuous_undo (hs : RuleSmooth d C P) (g : d.Word) :
    Continuous fun r : State X Y n => g.undo r :=
  (continuous_unrun hs g.attempts).congr fun r => (undo_eq g r).symm

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem continuous_preTest (hs : RuleSmooth d C P) (g : d.Word) (i : ℕ) :
    Continuous fun r : State X Y n => d.preTest g r i :=
  (continuous_unrun hs (g.attempts.drop i)).congr fun r => (preTest_eq g r i).symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem undo_join_of_not_mem (hl : ∀ j, (d.rules j).Local) (g : d.Word) (hg : g.Valid)
    (z : X ⊕ Y) (hz : d.blockOf z ∉ g.moving) (r : State X Y n) :
    joinState (g.undo r) z = joinState r z := by
  rw [undo_eq]
  exact unrun_join_of_not_mem hl _ z
    (fun a ha hs h => hz (moving_subset g hg a ha hs h)) r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem preTest_agree (hl : ∀ j, (d.rules j).Local) (g : d.Word) (hg : g.Valid)
    {s s' : State X Y n} (h : d.Agree g.sites s s') (i : ℕ) :
    d.Agree g.sites (d.preTest g s i) (d.preTest g s' i) := by
  rw [preTest_eq, preTest_eq]
  exact unrun_agree hl _ (fun a ha => patch_subset g hg a (List.mem_of_mem_drop ha)) h

/-! ### The local weight -/

omit [DecidableEq X] [DecidableEq Y] in
theorem localWeight_pos_iff (hp : RuleProperties d C P c₀ cPath) (g : d.Word)
    (r : State X Y n) :
    0 < d.localWeight g r ↔
      (∀ i, ¬ d.last g i → 0 < d.attemptDensity g r i) ∧
        ∀ z ∈ d.cutoffsFor g, 0 < d.cutoff z (g.undo r) := by
  classical
  have hjac : 0 < d.jacobian g r := by
    refine Finset.prod_pos fun i _ => ?_
    split
    · exact one_pos
    · exact ((hp.jacobian _ _).2.2 _).1
  have hdens : ∀ i, 0 ≤ d.attemptDensity g r i := by
    intro i
    obtain ⟨-, -, -, -, -, -, -, hpass, hfail, -⟩ := hp.normalized (g.attempt i).1
    unfold StepData.attemptDensity
    split
    · exact (hpass _).1
    · exact hfail _
  have hfac : ∀ i, 0 ≤ (if d.last g i then 1 else d.attemptDensity g r i) := by
    intro i
    split
    · exact zero_le_one
    · exact hdens i
  have hcut : ∀ z, 0 ≤ d.cutoff z (g.undo r) := fun z => ((hp.cutoff z).2.2 _).1
  unfold StepData.localWeight
  constructor
  · intro h
    have hne := h.ne'
    simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hne
    obtain ⟨⟨-, h1⟩, h2⟩ := hne
    refine ⟨fun i hi => (hdens i).lt_of_ne' ?_, fun z hz => (hcut z).lt_of_ne' (h2 z hz)⟩
    have h3 := h1 i (Finset.mem_univ _)
    rwa [ite_eq_right hi] at h3
  · rintro ⟨h1, h2⟩
    refine mul_pos (mul_pos hjac (Finset.prod_pos fun i _ => ?_)) (Finset.prod_pos h2)
    split
    · exact one_pos
    · next hi => exact h1 i hi

omit [DecidableEq X] [DecidableEq Y] in
/-- The local weight stays positive when the field changes off the sites met. -/
theorem localWeight_pos_congr (hp : RuleProperties d C P c₀ cPath) (g : d.Word)
    (hg : g.Valid) {s s' : State X Y n} (h : d.Agree g.sites s s')
    (hs : 0 < d.localWeight g s) : 0 < d.localWeight g s' := by
  rw [localWeight_pos_iff hp] at hs ⊢
  refine ⟨fun i hi => ?_, fun z hz => ?_⟩
  · have hpre := preTest_agree hp.locality g hg h i.val
    have hsub := patch_subset g hg (g.attempt i) (List.mem_ofFn.2 ⟨i, rfl⟩)
    have hloc := (hp.locality (g.attempt i).1).2.2.2 _ _
      (fun x hx => hpre (Sum.inl x) (hsub hx)) (fun y hy => hpre (Sum.inr y) (hsub hy))
    have heq : d.attemptDensity g s i = d.attemptDensity g s' i := by
      unfold StepData.attemptDensity
      split
      · exact hloc.1
      · exact hloc.2.1 _
    rw [← heq]
    exact hs.1 i hi
  · have hsub := cutoffPatch_subset hp g hg z hz
    have hagree : d.Agree g.sites (g.undo s) (g.undo s') := by
      rw [undo_eq, undo_eq]
      exact unrun_agree hp.locality _ (patch_subset g hg) h
    rw [← hp.cutoffLocal z (g.undo s) (g.undo s') fun w hw => hagree w (hsub hw)]
    exact hs.2 z hz

/-! ### Closed supports -/

/-- On the closed support of the local weight every test of the reconstructed
word is supported. -/
theorem supportedWord_undo (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (g : d.Word) (hg : g.Valid) (r : State X Y n) (hr : r ∈ d.closedSupport g) :
    SupportedWord (g.undo r) g.attempts := by
  intro k
  have hk : k.val < g.1.2.1.val := (length_attempts g) ▸ k.isLt
  have hlen : k.val < (List.ofFn g.attempt).length := k.isLt
  have hget : g.attempts[k] = g.attempt ⟨k.val, hk⟩ := List.getElem_ofFn hlen
  have hrun : runState (g.undo r) (g.attempts.take k.val) = d.preTest g r k.val := by
    rw [undo_eq, runState_take_unrun, preTest_eq]
  suffices h : Supported (g.attempt ⟨k.val, hk⟩) (d.preTest g r k.val) by
    rw [← hget, ← hrun] at h
    exact h
  unfold Supported
  split
  · trivial
  · next mark hmark =>
    have hsome : (g.attempt ⟨k.val, hk⟩).2.isSome := by rw [hmark]; rfl
    refine map_mem_closure (f := fun x => (d.preTest g x k.val, mark))
      ((continuous_preTest hs g k.val).prodMk continuous_const) hr fun x hx => ?_
    have h := ((localWeight_pos_iff hp g x).1 hx).1 ⟨k.val, hk⟩ (not_last g hg _ hsome)
    unfold StepData.attemptDensity at h
    rw [hmark] at h
    exact h

/-- Moves which miss the sites of `h` preserve the closed support of its weight. -/
theorem closedSupport_undo (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (g h : d.Word) (hg : g.Valid) (hh : h.Valid) (hdis : Disjoint g.moving h.sites)
    (r : State X Y n) (hr : r ∈ d.closedSupport h) : g.undo r ∈ d.closedSupport h := by
  refine map_mem_closure (f := fun x : State X Y n => g.undo x) (continuous_undo hs g) hr
    fun x hx => ?_
  refine localWeight_pos_congr hp h hh (fun z hz => ?_) hx
  exact (undo_join_of_not_mem hp.locality g hg z
    (fun hm => Finset.disjoint_left.1 hdis hm hz) x).symm

/-! ### Commutation -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem undo_comm (hl : ∀ j, (d.rules j).Local) (g h : d.Word) (hg : g.IsHistory d.cap)
    (hh : h.IsHistory d.cap) (hc : g.compatible h) (r : State X Y n) :
    g.undo (h.undo r) = h.undo (g.undo r) := by
  simp only [undo_eq]
  refine unrun_comm _ _ (fun a ha b hb s => ?_) r
  have hgh := moving_disjoint_sites hl g h hg hc
  have hhg := moving_disjoint_sites hl h g hh (compatible_symm g h hc)
  obtain ⟨j, o⟩ := a
  obtain ⟨k, o'⟩ := b
  cases o with
  | none => rfl
  | some mark =>
    cases o' with
    | none => rfl
    | some mark' =>
      refine symm_comm_of_comm _ _ (map_comm (hl j) (hl k) ?_ ?_ mark mark') s
      · exact hgh.mono (moving_subset g hg.1 _ ha rfl) (patch_subset h hh.1 _ hb)
      · exact hhg.mono (moving_subset h hh.1 _ hb rfl) (patch_subset g hg.1 _ ha)

end SigmaModel.HistoryInverseSupport
