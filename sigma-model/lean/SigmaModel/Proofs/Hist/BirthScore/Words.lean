module

public import SigmaModel.Defs.Hist.Hypotheses

/-!
# Inverse words and collections

Inverse moves act block by block, and words with disjoint label neighbourhoods
commute. Used by `HistoryBirthScore` (P2:L1835–1839, L2116–2119).
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryBirthScore

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath : ℝ} {P : ℕ}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem joinState_injective :
    Function.Injective (joinState : State X Y n → Config (X ⊕ Y) n) := by
  intro r s h
  have : splitState (joinState r) = splitState (joinState s) := congrArg splitState h
  exact this

/-- The inverse moves of a list of attempts, applied from the head. -/
@[expose] def inv (L : List (Attempt d.rules)) (r : State X Y n) : State X Y n :=
  L.foldl (fun z a => (attemptMap a).symm z) r

/-- The attempt changes spins in the block `x`. -/
@[expose] def moves (x : Site R R) (a : Attempt d.rules) : Bool :=
  a.2.isSome && decide (x ∈ (d.rules a.1).moving)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem inv_cons (a : Attempt d.rules) (L : List (Attempt d.rules)) (r : State X Y n) :
    inv (a :: L) r = inv L ((attemptMap a).symm r) := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem inv_append (L M : List (Attempt d.rules)) (r : State X Y n) :
    inv (L ++ M) r = inv M (inv L r) := List.foldl_append

omit [DecidableEq X] [DecidableEq Y] in
/-- A move which does not touch the block of `z` keeps the spin at `z`. -/
theorem symm_off (h : RuleProperties d C P c₀ cPath) (a : Attempt d.rules)
    (r : State X Y n) (z : X ⊕ Y) (hz : moves (d.blockOf z) a = false) :
    joinState ((attemptMap a).symm r) z = joinState r z := by
  obtain ⟨j, m⟩ := a
  cases m with
  | none => rfl
  | some mark =>
    have hm : d.blockOf z ∉ (d.rules j).moving := by
      simpa [moves] using hz
    set s := (attemptMap (⟨j, some mark⟩ : Attempt d.rules)).symm r with hs
    have hr : (d.rules j).map mark s = r := ((d.rules j).map mark).apply_symm_apply r
    obtain ⟨-, h1, h2, -⟩ := h.locality j
    rw [← hr]
    cases z with
    | inl x => exact (h1 s mark x hm).symm
    | inr y => exact (h2 s mark y hm).symm

omit [DecidableEq X] [DecidableEq Y] in
/-- Inverse moves act block by block. -/
theorem symm_block (h : RuleProperties d C P c₀ cPath) (a : Attempt d.rules)
    (o : Site R R) (r s : State X Y n)
    (hrs : ∀ z, d.blockOf z = o → joinState r z = joinState s z) :
    ∀ z, d.blockOf z = o →
      joinState ((attemptMap a).symm r) z = joinState ((attemptMap a).symm s) z := by
  obtain ⟨j, m⟩ := a
  cases m with
  | none => exact hrs
  | some mark =>
    have hb := (h.blockMap j mark).2 o r s (fun x hx => hrs (Sum.inl x) hx)
      (fun y hy => hrs (Sum.inr y) hy)
    intro z hz
    cases z with
    | inl x => exact hb.1 x hz
    | inr y => exact hb.2 y hz

omit [DecidableEq X] [DecidableEq Y] in
theorem inv_agree (h : RuleProperties d C P c₀ cPath) (L : List (Attempt d.rules))
    (A : Finset (Site R R)) (r s : State X Y n) (hrs : d.Agree A r s) :
    d.Agree A (inv L r) (inv L s) := by
  induction L generalizing r s with
  | nil => exact hrs
  | cons a L ih =>
    refine ih _ _ fun z hz => ?_
    exact symm_block h a (d.blockOf z) r s (fun w hw => hrs w (hw ▸ hz)) z rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem inv_off (h : RuleProperties d C P c₀ cPath) (L : List (Attempt d.rules))
    (r : State X Y n) (z : X ⊕ Y) (hL : ∀ a ∈ L, moves (d.blockOf z) a = false) :
    joinState (inv L r) z = joinState r z := by
  induction L generalizing r with
  | nil => rfl
  | cons a L ih =>
    rw [inv_cons, ih _ fun b hb => hL b (List.mem_cons_of_mem _ hb),
      symm_off h a r z (hL a List.mem_cons_self)]

omit [DecidableEq X] [DecidableEq Y] in
/-- Inverse moves with disjoint moving sets commute. -/
theorem symm_comm (h : RuleProperties d C P c₀ cPath) (a b : Attempt d.rules)
    (hab : ∀ x, moves x a = true → moves x b = false) (r : State X Y n) :
    (attemptMap a).symm ((attemptMap b).symm r) =
      (attemptMap b).symm ((attemptMap a).symm r) := by
  apply joinState_injective
  funext z
  by_cases ha : moves (d.blockOf z) a = true
  · have hb := hab _ ha
    rw [symm_off h b _ z hb]
    exact symm_block h a (d.blockOf z) _ r
      (fun w hw => symm_off h b r w (hw.symm ▸ hb)) z rfl
  · rw [Bool.not_eq_true] at ha
    rw [symm_off h a _ z ha]
    exact (symm_block h b (d.blockOf z) _ r
      (fun w hw => symm_off h a r w (hw.symm ▸ ha)) z rfl).symm

omit [DecidableEq X] [DecidableEq Y] in
theorem symm_inv_comm (h : RuleProperties d C P c₀ cPath) (a : Attempt d.rules)
    (M : List (Attempt d.rules)) (hab : ∀ b ∈ M, ∀ x, moves x a = true → moves x b = false)
    (r : State X Y n) :
    (attemptMap a).symm (inv M r) = inv M ((attemptMap a).symm r) := by
  induction M generalizing r with
  | nil => rfl
  | cons b M ih =>
    rw [inv_cons, inv_cons, ih (fun c hc => hab c (List.mem_cons_of_mem _ hc)),
      symm_comm h a b (hab b List.mem_cons_self)]

omit [DecidableEq X] [DecidableEq Y] in
theorem inv_comm (h : RuleProperties d C P c₀ cPath) (L M : List (Attempt d.rules))
    (hab : ∀ a ∈ L, ∀ b ∈ M, ∀ x, moves x a = true → moves x b = false)
    (r : State X Y n) : inv L (inv M r) = inv M (inv L r) := by
  induction L generalizing r with
  | nil => rfl
  | cons a L ih =>
    rw [inv_cons, inv_cons, symm_inv_comm h a M (hab a List.mem_cons_self),
      ih (fun c hc => hab c (List.mem_cons_of_mem _ hc))]

/-! ### Words -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem undo_eq (g : d.Word) (r : State X Y n) : g.undo r = inv g.attempts.reverse r := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem pending_subset (g : d.Word) (k : ℕ) : g.pending k ⊆ g.1.1 := by
  unfold Hist.Word.pending
  refine List.foldlRecOn (motive := fun A => A ⊆ g.1.1) _ _ subset_rfl fun A hA a _ => ?_
  obtain ⟨j, m⟩ := a
  cases m with
  | none => exact (Finset.erase_subset _ _).trans hA
  | some _ => exact Finset.union_subset hA Finset.inter_subset_right

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem attempt_facts {g : d.Word} (hg : g.Valid) {a : Attempt d.rules}
    (ha : a ∈ g.attempts) :
    a.1 ∈ g.1.1 ∧ (a.2.isSome = true → a.1 ∈ g.1.failures) := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨h1, h2, -⟩ := hg.2.1 i
  refine ⟨pending_subset g _ h1, fun hs => ?_⟩
  refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  rw [← h2]
  exact hs

omit [DecidableEq X] [DecidableEq Y] in
theorem moves_sites (h : RuleProperties d C P c₀ cPath) {g : d.Word} (hg : g.Valid)
    {a : Attempt d.rules} (ha : a ∈ g.attempts) {x : Site R R} (hx : moves x a = true) :
    x ∈ g.sites := by
  simp only [moves, Bool.and_eq_true, decide_eq_true_eq] at hx
  exact Finset.mem_biUnion.mpr ⟨a.1, (attempt_facts hg ha).1, (h.locality a.1).1 hx.2⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem still_of_not_mem (h : RuleProperties d C P c₀ cPath) {g : d.Word} (hg : g.Valid)
    {x : Site R R} (hx : x ∉ g.sites) : ∀ a ∈ g.attempts.reverse, moves x a = false := by
  intro a ha
  rw [← Bool.not_eq_true]
  exact fun hm => hx (moves_sites h hg (List.mem_reverse.mp ha) hm)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem countP_le {g : d.Word} (hg : g.Valid) (x : Site R R) :
    g.attempts.reverse.countP (moves x) ≤ g.1.count := by
  rw [List.countP_reverse]
  refine (List.countP_mono_left (q := fun a => a.2.isSome) fun a _ ha => ?_).trans ?_
  · simp only [moves, Bool.and_eq_true] at ha
    exact ha.1
  unfold Hist.Word.attempts Shape.count
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  have hnd : ((List.finRange g.1.2.1.val).filter
      ((fun a : Attempt d.rules => a.2.isSome) ∘ g.attempt)).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun i hi => ?_
  rw [List.mem_toFinset, List.mem_filter] at hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [← (hg.2.1 i).2.1]
  exact hi.2

omit [DecidableEq X] [DecidableEq Y] in
/-- Failures of compatible histories change different blocks. -/
theorem compat_moves (h : RuleProperties d C P c₀ cPath) {g k : d.Word}
    (hg : g.IsHistory d.cap) (hk : k.Valid) (hgk : g.compatible k)
    {a b : Attempt d.rules} (ha : a ∈ g.attempts) (hb : b ∈ k.attempts) (x : Site R R)
    (hx : moves x a = true) : moves x b = false := by
  rw [← Bool.not_eq_true]
  intro hy
  simp only [moves, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  have hbk := (attempt_facts hk hb).1
  refine Finset.disjoint_left.mp hgk ?_ hbk
  rw [hg.2.2.1]
  refine Finset.mem_biUnion.mpr ⟨a.1, (attempt_facts hg.1 ha).2 hx.1, ?_⟩
  have hadj : adjacent d.rules a.1 b.1 := Finset.ne_empty_of_mem (Finset.mem_inter.mpr
    ⟨(h.locality a.1).1 hx.2, (h.locality b.1).1 hy.2⟩)
  classical
  unfold neighbours
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)

omit [DecidableEq X] [DecidableEq Y] in
theorem undo_comm (h : RuleProperties d C P c₀ cPath) {g k : d.Word}
    (hg : g.IsHistory d.cap) (hk : k.Valid) (hgk : g.compatible k) (r : State X Y n) :
    g.undo (k.undo r) = k.undo (g.undo r) := by
  rw [undo_eq, undo_eq, undo_eq, undo_eq]
  exact inv_comm h _ _ (fun a ha b hb x => compat_moves h hg hk hgk
    (List.mem_reverse.mp ha) (List.mem_reverse.mp hb) x) r

/-! ### Collections -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mem_memberList (γ : d.Collection) (g : d.Word) :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  unfold memberList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨j, Sum.getRight?_eq_some_iff.mp hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, by simp [hj]⟩
    rw [Finset.mem_sort]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem member_history {γ : d.Collection} (hγ : Collection.Valid d.cap γ) {g : d.Word}
    (hg : g ∈ memberList γ) : g.IsHistory d.cap := by
  obtain ⟨j, hj⟩ := (mem_memberList γ g).mp hg
  exact (hγ.1 j g hj).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem memberList_pairwise {γ : d.Collection} (hγ : Collection.Valid d.cap γ) :
    (memberList γ).Pairwise Word.compatible := by
  unfold memberList
  refine List.Pairwise.filterMap _ ?_ ((members γ).sort_nodup (· ≤ ·))
  intro j k hjk g hg h' hh
  exact hγ.2 j k g h' hjk (Sum.getRight?_eq_some_iff.mp hg)
    (Sum.getRight?_eq_some_iff.mp hh)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem undoAll_eq (γ : d.Collection) (r : State X Y n) :
    Collection.undo γ r = inv ((memberList γ).flatMap fun g => g.attempts.reverse) r := by
  unfold Collection.undo
  generalize memberList γ = L
  induction L generalizing r with
  | nil => rfl
  | cons g L ih => rw [List.foldl_cons, List.flatMap_cons, inv_append, ih, undo_eq]

omit [DecidableEq X] [DecidableEq Y] in
/-- At most one member of a collection changes a given block. -/
theorem pow_countP_le (h : RuleProperties d C P c₀ cPath) (L : List d.Word)
    (hL : ∀ g ∈ L, g.IsHistory d.cap) (hp : L.Pairwise Word.compatible) (x : Site R R)
    (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ρ ^ (L.flatMap fun g => g.attempts.reverse).countP (moves x) ≤
      1 + (L.map fun g => if x ∈ g.sites then ρ ^ g.1.count else 0).sum := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hsum : ∀ M : List d.Word,
      0 ≤ (M.map fun g => if x ∈ g.sites then ρ ^ g.1.count else 0).sum := by
    intro M
    refine List.sum_nonneg fun t ht => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp ht
    split
    · exact pow_nonneg hρ0 _
    · exact le_rfl
  induction L with
  | nil => simp
  | cons g L ih =>
    rw [List.pairwise_cons] at hp
    have hg := hL g List.mem_cons_self
    rw [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons]
    by_cases h0 : g.attempts.reverse.countP (moves x) = 0
    · rw [h0, zero_add]
      refine (ih (fun k hk => hL k (List.mem_cons_of_mem _ hk)) hp.2).trans ?_
      have : 0 ≤ if x ∈ g.sites then ρ ^ g.1.count else 0 := by
        split
        · exact pow_nonneg hρ0 _
        · exact le_rfl
      linarith
    · obtain ⟨a, ha, hax⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero h0)
      have ha' := List.mem_reverse.mp ha
      have htail : (L.flatMap fun g => g.attempts.reverse).countP (moves x) = 0 := by
        rw [List.countP_eq_zero]
        intro b hb
        obtain ⟨k, hk, hbk⟩ := List.mem_flatMap.mp hb
        rw [Bool.not_eq_true]
        exact compat_moves h hg (hL k (List.mem_cons_of_mem _ hk)).1 (hp.1 k hk) ha'
          (List.mem_reverse.mp hbk) x hax
      rw [htail, add_zero, ite_eq_left (moves_sites h hg.1 ha' hax)]
      have h1 := pow_le_pow_right₀ hρ (countP_le hg.1 x)
      linarith [hsum L]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The slot of an added history is empty. -/
theorem insert_eq {γ : d.Collection} (hγ : Collection.Valid d.cap γ) {g : d.Word}
    (hg : g.IsHistory d.cap) (hc : ∀ k ∈ memberList γ, g.compatible k) :
    ∃ j, j ∈ g.1.failures ∧ (∀ k ∈ g.1.failures, j ≤ k) ∧ γ j = Sum.inl () ∧
      Collection.insert γ g = Function.update γ j (Sum.inr g) := by
  have hne : g.1.failures.Nonempty := hg.2.1.1
  refine ⟨g.1.failures.min' hne, Finset.min'_mem _ _, fun k hk => Finset.min'_le _ _ hk,
    ?_, ?_⟩
  · set j := g.1.failures.min' hne with hj
    have hjf : j ∈ g.1.failures := Finset.min'_mem _ _
    cases hγj : γ j with
    | inl u => rfl
    | inr k =>
      exfalso
      have hk := hγ.1 j k hγj
      have hmem : k ∈ memberList γ := (mem_memberList γ k).mpr ⟨j, hγj⟩
      have hsub : ∀ w : d.Word, w.IsHistory d.cap → j ∈ w.1.failures → j ∈ w.1.1 := by
        intro w hw hjw
        rw [hw.2.2.1]
        refine Finset.mem_biUnion.mpr ⟨j, hjw, ?_⟩
        unfold neighbours
        exact Finset.mem_insert_self _ _
      exact Finset.disjoint_left.mp (hc k hmem) (hsub g hg hjf) (hsub k hk.1 hk.2.1)
  · unfold Collection.insert
    rw [dite_eq_left hne]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insert_valid {γ : d.Collection} (hγ : Collection.Valid d.cap γ) {g : d.Word}
    (hg : g.IsHistory d.cap) (hc : ∀ k ∈ memberList γ, g.compatible k) :
    Collection.Valid d.cap (Collection.insert γ g) := by
  obtain ⟨j, hj, hjmin, hγj, he⟩ := insert_eq hγ hg hc
  rw [he]
  have hold : ∀ i k, i ≠ j → Function.update γ j (Sum.inr g) i = Sum.inr k →
      γ i = Sum.inr k := by
    intro i k hi hik
    rwa [Function.update_of_ne hi] at hik
  have hnew : ∀ k, Function.update γ j (Sum.inr g) j = Sum.inr k → k = g := by
    intro k hk
    rw [Function.update_self] at hk
    exact (Sum.inr.inj hk).symm
  refine ⟨fun i k hik => ?_, fun i i' k k' hii hik hik' => ?_⟩
  · by_cases hi : i = j
    · subst i
      rw [hnew k hik]
      exact ⟨hg, hj, hjmin⟩
    · exact hγ.1 i k (hold i k hi hik)
  · by_cases hi : i = j
    · subst i
      rw [hnew k hik]
      have h' := hold i' k' hii.symm hik'
      exact hc k' ((mem_memberList γ k').mpr ⟨i', h'⟩)
    · by_cases hi' : i' = j
      · subst i'
        rw [hnew k' hik']
        have h' := hold i k hi hik
        have := hc k ((mem_memberList γ k).mpr ⟨i, h'⟩)
        exact Disjoint.symm this
      · exact hγ.2 i i' k k' hii (hold i k hi hik) (hold i' k' hi' hik')

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insert_perm {γ : d.Collection} (hγ : Collection.Valid d.cap γ) {g : d.Word}
    (hg : g.IsHistory d.cap) (hc : ∀ k ∈ memberList γ, g.compatible k) :
    (memberList (Collection.insert γ g)).Perm (g :: memberList γ) := by
  obtain ⟨j, -, -, hγj, he⟩ := insert_eq hγ hg hc
  rw [he]
  have hjn : j ∉ members γ := by
    simp [members, hγj]
  have hm : members (Function.update γ j (Sum.inr g)) = Insert.insert j (members γ) := by
    ext i
    by_cases hi : i = j
    · subst i
      simp [members]
    · simp [members, hi]
  have hs : ((members (Function.update γ j (Sum.inr g))).sort (· ≤ ·)).Perm
      (j :: (members γ).sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, Finset.sort_eq, hm, Finset.insert_val_of_notMem hjn,
      ← Multiset.cons_coe, Finset.sort_eq]
  refine (hs.filterMap _).trans ?_
  rw [List.filterMap_cons_some (b := g) (by simp)]
  refine List.Perm.cons _ (List.Perm.of_eq ?_)
  refine List.filterMap_congr fun i hi => ?_
  rw [Finset.mem_sort] at hi
  rw [Function.update_of_ne fun hij => hjn (by rwa [hij] at hi)]

omit [DecidableEq X] [DecidableEq Y] in
/-- Undoing an added history commutes with undoing the collection. -/
theorem undo_insert (h : RuleProperties d C P c₀ cPath) {γ : d.Collection}
    (hγ : Collection.Valid d.cap γ) {g : d.Word} (hg : g.IsHistory d.cap)
    (hc : ∀ k ∈ memberList γ, g.compatible k) (r : State X Y n) :
    Collection.undo (Collection.insert γ g) r = g.undo (Collection.undo γ r) := by
  have hv := insert_valid hγ hg hc
  have hp := insert_perm hγ hg hc
  unfold Collection.undo
  rw [List.Perm.foldl_eq' hp]
  · rw [List.foldl_cons]
    have key : ∀ L : List d.Word, (∀ k ∈ L, k.Valid ∧ g.compatible k) → ∀ r : State X Y n,
        L.foldl (fun z w => w.undo z) (g.undo r) =
          g.undo (L.foldl (fun z w => w.undo z) r) := by
      intro L
      induction L with
      | nil => intro _ r; rfl
      | cons k L ih =>
        intro hL r
        have hk := hL k List.mem_cons_self
        rw [List.foldl_cons, List.foldl_cons, ← undo_comm h hg hk.1 hk.2,
          ih (fun w hw => hL w (List.mem_cons_of_mem _ hw))]
    exact key _ (fun k hk => ⟨(member_history hγ hk).1, hc k hk⟩) r
  · intro x hx y hy z
    obtain ⟨i, hi⟩ := (mem_memberList _ x).mp hx
    obtain ⟨j, hj⟩ := (mem_memberList _ y).mp hy
    by_cases hij : i = j
    · rw [hij, hj] at hi
      rw [Sum.inr.inj hi]
    · exact undo_comm h (hv.1 j y hj).1 (hv.1 i x hi).1.1 (hv.2 j i y x (Ne.symm hij) hj hi) z

end SigmaModel.HistoryBirthScore
