module

public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Marked maps and marked words for `HistoryInverseSupport` (P2:L1827–1857)

Continuity of the marked maps and their inverses, locality of the inverse maps,
commutation of maps with separated moving sets, and forward words: descent in the
chart and preimages in a growing family of sets.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryInverseSupport

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem state_ext {r r' : State X Y n} (h : ∀ z, joinState r z = joinState r' z) : r = r' :=
  Prod.ext (funext fun x => h (Sum.inl x)) (funext fun y => h (Sum.inr y))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem join_split (f : Config (X ⊕ Y) n) : joinState (splitState f) = f := by
  funext z
  cases z <;> rfl

/-! ### One marked map -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem map_join_of_not_mem {j : J} (hl : (d.rules j).Local) (mark : (d.rules j).Mark)
    (r : State X Y n) (z : X ⊕ Y) (hz : d.blockOf z ∉ (d.rules j).moving) :
    joinState ((d.rules j).map mark r) z = joinState r z := by
  cases z with
  | inl x => exact hl.2.1 r mark x hz
  | inr y => exact hl.2.2.1 r mark y hz

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem map_join_congr {j : J} (hl : (d.rules j).Local) (mark : (d.rules j).Mark)
    {r r' : State X Y n} (h : d.Agree (d.rules j).patch r r') (z : X ⊕ Y)
    (hz : d.blockOf z ∈ (d.rules j).moving) :
    joinState ((d.rules j).map mark r) z = joinState ((d.rules j).map mark r') z := by
  have h4 := hl.2.2.2 r r' (fun x hx => h (Sum.inl x) hx) (fun y hy => h (Sum.inr y) hy)
  cases z with
  | inl x => exact h4.2.2.1 mark x hz
  | inr y => exact h4.2.2.2 mark y hz

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem symm_join_of_not_mem {j : J} (hl : (d.rules j).Local) (mark : (d.rules j).Mark)
    (r : State X Y n) (z : X ⊕ Y) (hz : d.blockOf z ∉ (d.rules j).moving) :
    joinState (((d.rules j).map mark).symm r) z = joinState r z := by
  have h := map_join_of_not_mem hl mark (((d.rules j).map mark).symm r) z hz
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- The inverse map preserves agreement on any set containing the patch. -/
theorem symm_agree {j : J} (hl : (d.rules j).Local) (mark : (d.rules j).Mark)
    {A : Finset (Site R R)} (hA : (d.rules j).patch ⊆ A) {s s' : State X Y n}
    (h : d.Agree A s s') :
    d.Agree A (((d.rules j).map mark).symm s) (((d.rules j).map mark).symm s') := by
  classical
  have hfix := symm_join_of_not_mem hl mark s
  have hfix' := symm_join_of_not_mem hl mark s'
  have hTt : (d.rules j).map mark (((d.rules j).map mark).symm s) = s :=
    Equiv.apply_symm_apply _ _
  set t := ((d.rules j).map mark).symm s
  set t' := ((d.rules j).map mark).symm s' with ht'
  let u : State X Y n := splitState fun z =>
    if d.blockOf z ∈ (d.rules j).moving then joinState t z else joinState t' z
  have hu : ∀ z, joinState u z =
      if d.blockOf z ∈ (d.rules j).moving then joinState t z else joinState t' z :=
    fun z => congrFun (join_split _) z
  have htu : d.Agree (d.rules j).patch t u := by
    intro z hz
    rw [hu]
    split_ifs with hm
    · rfl
    · rw [hfix z hm, hfix' z hm]
      exact h z (hA hz)
  have hTu : (d.rules j).map mark u = s' := by
    apply state_ext
    intro z
    by_cases hm : d.blockOf z ∈ (d.rules j).moving
    · rw [← map_join_congr hl mark htu z hm, hTt]
      exact h z (hA (hl.1 hm))
    · rw [map_join_of_not_mem hl mark u z hm, hu, ite_eq_right hm, hfix' z hm]
  have hut : t' = u := ((d.rules j).map mark).symm_apply_eq.2 hTu.symm
  intro z hz
  by_cases hm : d.blockOf z ∈ (d.rules j).moving
  · rw [hut, hu, ite_eq_left hm]
  · rw [hfix z hm, hfix' z hm]
    exact h z hz

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem map_comm {j k : J} (hj : (d.rules j).Local) (hk : (d.rules k).Local)
    (hjk : Disjoint (d.rules j).moving (d.rules k).patch)
    (hkj : Disjoint (d.rules k).moving (d.rules j).patch)
    (mark : (d.rules j).Mark) (mark' : (d.rules k).Mark) (r : State X Y n) :
    (d.rules j).map mark ((d.rules k).map mark' r) =
      (d.rules k).map mark' ((d.rules j).map mark r) := by
  have h1 : d.Agree (d.rules j).patch ((d.rules k).map mark' r) r := fun z hz =>
    map_join_of_not_mem hk mark' r z fun hm => Finset.disjoint_left.1 hkj hm hz
  have h2 : d.Agree (d.rules k).patch ((d.rules j).map mark r) r := fun z hz =>
    map_join_of_not_mem hj mark r z fun hm => Finset.disjoint_left.1 hjk hm hz
  apply state_ext
  intro z
  by_cases hmj : d.blockOf z ∈ (d.rules j).moving
  · have hmk : d.blockOf z ∉ (d.rules k).moving :=
      fun hm => Finset.disjoint_left.1 hkj hm (hj.1 hmj)
    rw [map_join_congr hj mark h1 z hmj, map_join_of_not_mem hk mark' _ z hmk]
  · by_cases hmk : d.blockOf z ∈ (d.rules k).moving
    · rw [map_join_of_not_mem hj mark _ z hmj, map_join_congr hk mark' h2 z hmk]
    · rw [map_join_of_not_mem hj mark _ z hmj, map_join_of_not_mem hk mark' _ z hmk,
        map_join_of_not_mem hk mark' _ z hmk, map_join_of_not_mem hj mark _ z hmj]

theorem symm_comm_of_comm {α : Type*} (A B : α ≃ α) (h : ∀ x, A (B x) = B (A x)) (s : α) :
    A.symm (B.symm s) = B.symm (A.symm s) := by
  rw [A.symm_apply_eq, B.symm_apply_eq, ← h, B.apply_symm_apply, A.apply_symm_apply]

/-! ### Continuity -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem continuous_join (z : X ⊕ Y) : Continuous fun s : State X Y n => joinState s z := by
  cases z with
  | inl x => exact (continuous_apply x).comp continuous_fst
  | inr y => exact (continuous_apply y).comp continuous_snd

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem continuous_marked (hs : RuleSmooth d C P) (j : J) (mark : (d.rules j).Mark)
    (T : State X Y n → State X Y n)
    (hT : T = (d.rules j).map mark ∨ T = ((d.rules j).map mark).symm) :
    Continuous T := by
  have hz : ∀ z, Continuous fun s => joinState (T s) z := by
    intro z
    apply continuous_induced_rng.2
    have hc : Continuous fun s : State X Y n => fun w => (joinState s w : Amb n) :=
      continuous_pi fun w => continuous_subtype_val.comp (continuous_join w)
    have h := (hs.maps j mark z T hT).continuousOn.comp_continuous hc
      (fun s => CompactLocalCentres.ambientChart_coe _ _ (Set.mem_univ _))
    refine h.congr fun s => ?_
    exact CompactLocalCentres.normalizedExtension_coe _ (joinState s)
  exact Continuous.prodMk (continuous_pi fun x => hz (Sum.inl x))
    (continuous_pi fun y => hz (Sum.inr y))

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem continuous_attempt_symm (hs : RuleSmooth d C P) (a : Attempt d.rules) :
    Continuous (attemptMap a).symm := by
  obtain ⟨j, o⟩ := a
  cases o with
  | none => exact continuous_id
  | some mark => exact continuous_marked hs j mark _ (Or.inr rfl)

/-! ### Words -/

/-- The inverse word, undoing the last attempt first. -/
def unrun (L : List (Attempt d.rules)) (r : State X Y n) : State X Y n :=
  L.foldr (fun a z => (attemptMap a).symm z) r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem unrun_eq_foldl_reverse (L : List (Attempt d.rules)) (r : State X Y n) :
    L.reverse.foldl (fun z a => (attemptMap a).symm z) r = unrun L r := by
  rw [List.foldl_reverse]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem unrun_nil (r : State X Y n) : unrun ([] : List (Attempt d.rules)) r = r := by
  simp [unrun]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem unrun_cons (a : Attempt d.rules) (L : List (Attempt d.rules)) (r : State X Y n) :
    unrun (a :: L) r = (attemptMap a).symm (unrun L r) := by
  simp [unrun]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem unrun_append (L M : List (Attempt d.rules)) (r : State X Y n) :
    unrun (L ++ M) r = unrun L (unrun M r) := by
  simp [unrun, List.foldr_append]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem runState_cons (a : Attempt d.rules) (L : List (Attempt d.rules)) (w : State X Y n) :
    runState w (a :: L) = runState (attemptMap a w) L := by
  simp [runState]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem runState_append (L M : List (Attempt d.rules)) (w : State X Y n) :
    runState w (L ++ M) = runState (runState w L) M := by
  simp [runState, List.foldl_append]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem runState_unrun (L : List (Attempt d.rules)) (r : State X Y n) :
    runState (unrun L r) L = r := by
  induction L with
  | nil => simp [unrun, runState]
  | cons a L ih => rw [unrun_cons, runState_cons, Equiv.apply_symm_apply, ih]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem runState_take_unrun (L : List (Attempt d.rules)) (r : State X Y n) (k : ℕ) :
    runState (unrun L r) (L.take k) = unrun (L.drop k) r := by
  have h : unrun L r = unrun (L.take k) (unrun (L.drop k) r) := by
    rw [← unrun_append, List.take_append_drop]
  rw [h, runState_unrun]

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem continuous_unrun (hs : RuleSmooth d C P) (L : List (Attempt d.rules)) :
    Continuous (unrun L) := by
  induction L with
  | nil => exact continuous_id.congr fun r => (unrun_nil r).symm
  | cons a L ih =>
    exact ((continuous_attempt_symm hs a).comp ih).congr fun r => (unrun_cons a L r).symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem unrun_join_of_not_mem (hl : ∀ j, (d.rules j).Local) (L : List (Attempt d.rules))
    (z : X ⊕ Y) (hz : ∀ a ∈ L, a.2.isSome → d.blockOf z ∉ (d.rules a.1).moving)
    (r : State X Y n) : joinState (unrun L r) z = joinState r z := by
  induction L with
  | nil => rw [unrun_nil]
  | cons a L ih =>
    rw [unrun_cons, ← ih fun b hb => hz b (List.mem_cons_of_mem a hb)]
    have ha := hz a List.mem_cons_self
    obtain ⟨j, o⟩ := a
    cases o with
    | none => rfl
    | some mark => exact symm_join_of_not_mem (hl j) mark _ z (ha rfl)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem unrun_agree (hl : ∀ j, (d.rules j).Local) (L : List (Attempt d.rules))
    {A : Finset (Site R R)} (hA : ∀ a ∈ L, (d.rules a.1).patch ⊆ A) {s s' : State X Y n}
    (h : d.Agree A s s') : d.Agree A (unrun L s) (unrun L s') := by
  induction L with
  | nil => rwa [unrun_nil, unrun_nil]
  | cons a L ih =>
    rw [unrun_cons, unrun_cons]
    have ih' := ih fun b hb => hA b (List.mem_cons_of_mem a hb)
    have ha := hA a List.mem_cons_self
    obtain ⟨j, o⟩ := a
    cases o with
    | none => exact ih'
    | some mark => exact symm_agree (hl j) mark ha ih'

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- Two words whose attempts commute pairwise commute. -/
theorem unrun_comm (L M : List (Attempt d.rules))
    (h : ∀ a ∈ L, ∀ b ∈ M, ∀ s : State X Y n,
      (attemptMap a).symm ((attemptMap b).symm s) =
        (attemptMap b).symm ((attemptMap a).symm s))
    (r : State X Y n) : unrun L (unrun M r) = unrun M (unrun L r) := by
  have one : ∀ a ∈ L, ∀ s : State X Y n,
      (attemptMap a).symm (unrun M s) = unrun M ((attemptMap a).symm s) := by
    intro a ha s
    have hM := h a ha
    clear h
    induction M with
    | nil => rw [unrun_nil, unrun_nil]
    | cons b M ih =>
      rw [unrun_cons, unrun_cons, hM b List.mem_cons_self,
        ih fun c hc => hM c (List.mem_cons_of_mem b hc)]
  clear h
  induction L with
  | nil => rw [unrun_nil, unrun_nil]
  | cons a L ih =>
    rw [unrun_cons, unrun_cons, ih fun b hb => one b (List.mem_cons_of_mem a hb),
      one a List.mem_cons_self]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem supportedWord_nil (w : State X Y n) :
    SupportedWord w ([] : List (Attempt d.rules)) :=
  fun k => k.elim0

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem supportedWord_cons (a : Attempt d.rules) (L : List (Attempt d.rules))
    (w : State X Y n) :
    SupportedWord w (a :: L) ↔ Supported a w ∧ SupportedWord (attemptMap a w) L :=
  Fin.forall_fin_succ

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem supportedWord_append (L M : List (Attempt d.rules)) (w : State X Y n)
    (hL : SupportedWord w L) (hM : SupportedWord (runState w L) M) :
    SupportedWord w (L ++ M) := by
  induction L generalizing w with
  | nil => simpa [runState] using hM
  | cons a L ih =>
    rw [supportedWord_cons] at hL
    rw [runState_cons] at hM
    rw [List.cons_append, supportedWord_cons]
    exact ⟨hL.1, ih _ hL.2 hM⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- A supported word ending in the chart starts in it, and the energy drops by at
least `c₀` for every failure (P2:L1847–1850). -/
theorem chart_descent (hp : RuleProperties d C P c₀ cPath) (word : List (Attempt d.rules))
    (w : State X Y n) (hw : SupportedWord w word) (hend : runState w word ∈ d.chart) :
    w ∈ d.chart ∧ c₀ * (word.countP fun a => a.2.isSome) ≤
      d.energy w - d.energy (runState w word) := by
  induction word generalizing w with
  | nil => exact ⟨by simpa [runState] using hend, by simp [runState]⟩
  | cons a L ih =>
    rw [supportedWord_cons] at hw
    rw [runState_cons] at hend ⊢
    obtain ⟨hc, he⟩ := ih _ hw.2 hend
    have ha := hw.1
    obtain ⟨j, o⟩ := a
    cases o with
    | none =>
      refine ⟨hc, ?_⟩
      rw [List.countP_cons_of_neg (by simp)]
      exact he
    | some mark =>
      obtain ⟨hwc, -, hdrop⟩ := hp.descent j mark w ha (Or.inr hc)
      refine ⟨hwc, ?_⟩
      rw [List.countP_cons_of_pos (by simp), Nat.cast_add_one, mul_add, mul_one]
      change c₀ * _ ≤ d.energy ((d.rules j).map mark w) - _ at he
      change c₀ * _ + c₀ ≤
        d.energy w - d.energy (runState ((d.rules j).map mark w) L)
      change c₀ * _ ≤ _ - d.energy (runState ((d.rules j).map mark w) L) at he
      linarith

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- Preimages along a supported word, in a family of sets closed under one inverse
move. -/
theorem word_preimage (S : ℕ → Set (State X Y n)) (hmono : ∀ m, S m ⊆ S (m + 1))
    (hstep : ∀ m j mark t, (t, mark) ∈ (d.rules j).support →
      (d.rules j).map mark t ∈ S m → t ∈ S (m + 1))
    (word : List (Attempt d.rules)) (w : State X Y n) (hw : SupportedWord w word) (m : ℕ)
    (hend : runState w word ∈ S m) : w ∈ S (m + word.length) := by
  induction word generalizing w with
  | nil => simpa [runState] using hend
  | cons a L ih =>
    rw [supportedWord_cons] at hw
    rw [runState_cons] at hend
    have h := ih _ hw.2 hend
    have ha := hw.1
    obtain ⟨j, o⟩ := a
    rw [List.length_cons, ← Nat.add_assoc]
    cases o with
    | none => exact hmono _ h
    | some mark => exact hstep _ j mark w ha h

end SigmaModel.HistoryInverseSupport
