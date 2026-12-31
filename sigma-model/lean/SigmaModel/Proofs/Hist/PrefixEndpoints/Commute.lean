module

public import SigmaModel.Defs.Hist.Prefix

/-!
# `HistoryPrefixEndpoints`: reordering of selected moves

P2:L1931–1945. A selection of failures of a word which is closed under earlier
failures at adjacent labels reads, before each of its moves, the same field on
the patch as the original word. So the composition depends only on the set of
selected moves.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryPrefixEndpoints

variable {X Y B J : Type} [Fintype J] [LinearOrder J] [DecidableEq B] {block : X → B}
  {obsBlock : Y → B} {n : ℕ} {rules : J → MoveRule X Y B block obsBlock n}

/-- The attempt moves the coordinate `w`. -/
def Writes (a : Attempt rules) (w : X ⊕ Y) : Prop :=
  a.2.isSome = true ∧ Sum.elim block obsBlock w ∈ (rules a.1).moving

/-- Two states agree on all coordinates in the blocks of `A`. -/
def AgreeOn (block : X → B) (obsBlock : Y → B) (A : Finset B)
    (r r' : Config X n × Config Y n) : Prop :=
  ∀ w : X ⊕ Y, Sum.elim block obsBlock w ∈ A → joinState r w = joinState r' w

theorem eq_of_joinState {r r' : Config X n × Config Y n}
    (h : ∀ w, joinState r w = joinState r' w) : r = r' :=
  Prod.ext (funext fun x => h (Sum.inl x)) (funext fun y => h (Sum.inr y))

omit [Fintype J] [LinearOrder J] in
theorem apply_of_not_writes (hloc : ∀ j, (rules j).Local) (a : Attempt rules)
    (r : Config X n × Config Y n) {w : X ⊕ Y} (h : ¬ Writes a w) :
    joinState (attemptMap a r) w = joinState r w := by
  obtain ⟨j, o⟩ := a
  cases o with
  | none => rfl
  | some mark =>
    have hw : Sum.elim block obsBlock w ∉ (rules j).moving := fun hm => h ⟨rfl, hm⟩
    cases w with
    | inl x => exact (hloc j).2.1 r mark x hw
    | inr y => exact (hloc j).2.2.1 r mark y hw

omit [Fintype J] [LinearOrder J] in
theorem apply_congr (hloc : ∀ j, (rules j).Local) (a : Attempt rules)
    {r r' : Config X n × Config Y n} {w : X ⊕ Y} (h : Writes a w)
    (hr : AgreeOn block obsBlock (rules a.1).patch r r') :
    joinState (attemptMap a r) w = joinState (attemptMap a r') w := by
  obtain ⟨j, o⟩ := a
  cases o with
  | none => simp [Writes] at h
  | some mark =>
    have hl := (hloc j).2.2.2 r r' (fun x hx => hr (Sum.inl x) hx)
      (fun y hy => hr (Sum.inr y) hy)
    cases w with
    | inl x => exact hl.2.2.1 mark x h.2
    | inr y => exact hl.2.2.2 mark y h.2

omit [Fintype J] [LinearOrder J] in
theorem fail_congr (hloc : ∀ j, (rules j).Local) (j : J)
    {r r' : Config X n × Config Y n}
    (hr : AgreeOn block obsBlock (rules j).patch r r') (mark : (rules j).Mark) :
    (rules j).fail (r, mark) = (rules j).fail (r', mark) :=
  ((hloc j).2.2.2 r r' (fun x hx => hr (Sum.inl x) hx)
    (fun y hy => hr (Sum.inr y) hy)).2.1 mark

omit [Fintype J] [LinearOrder J] in
theorem runState_of_not_writes (hloc : ∀ j, (rules j).Local) (l : List (Attempt rules))
    (r : Config X n × Config Y n) {w : X ⊕ Y} (h : ∀ a ∈ l, ¬ Writes a w) :
    joinState (runState r l) w = joinState r w := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    change joinState (runState (attemptMap a r) l) w = _
    rw [ih _ fun b hb => h b (List.mem_cons_of_mem _ hb),
      apply_of_not_writes hloc a r (h a List.mem_cons_self)]

omit [Fintype J] [LinearOrder J] in
theorem runState_last (hloc : ∀ j, (rules j).Local) (l₁ l₂ : List (Attempt rules))
    (a : Attempt rules) (r : Config X n × Config Y n) {w : X ⊕ Y}
    (h : ∀ b ∈ l₂, ¬ Writes b w) :
    joinState (runState r (l₁ ++ a :: l₂)) w =
      joinState (attemptMap a (runState r l₁)) w := by
  have e : runState r (l₁ ++ a :: l₂) = runState (attemptMap a (runState r l₁)) l₂ := by
    simp [runState, List.foldl_append]
  rw [e, runState_of_not_writes hloc l₂ _ h]

theorem squareAdjacent_of_block {j k : J} {b : B} (hj : b ∈ (rules j).patch)
    (hk : b ∈ (rules k).patch) : squareAdjacent rules j k := by
  classical
  refine ⟨k, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    exact Finset.ne_empty_of_mem (Finset.mem_inter.mpr ⟨hj, hk⟩)
  · exact Finset.mem_insert_self _ _

variable {N : ℕ}

/-- A selection of failures, closed under earlier failures at adjacent labels, and
listed in an order which respects time on adjacent labels. -/
structure ClosedSelection (f : Fin N → Attempt rules) (sel : List (Fin N)) : Prop where
  nodup : sel.Nodup
  fails : ∀ i ∈ sel, (f i).2.isSome = true
  closed : ∀ i k, k ∈ sel → (f i).2.isSome = true → i < k →
    squareAdjacent rules (f i).1 (f k).1 → i ∈ sel ∧ sel.idxOf i < sel.idxOf k

variable {f : Fin N → Attempt rules} {sel : List (Fin N)}

private theorem take_split {l : List (Fin N)} {i : Fin N} (hi : i ∈ l) :
    l = l.take (l.idxOf i) ++ i :: l.drop (l.idxOf i + 1) := by
  have hlt := List.idxOf_lt_length_iff.mpr hi
  have h := List.drop_eq_getElem_cons hlt
  rw [List.getElem_idxOf hlt] at h
  rw [← h, List.take_append_drop]

private theorem mem_take_idx {l : List (Fin N)} (hn : l.Nodup) {i : Fin N} {p : ℕ}
    (hi : i ∈ l.take p) : i ∈ l ∧ l.idxOf i < p := by
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hi
  have hk' : k < l.length := by omega
  refine ⟨List.getElem_mem hk', ?_⟩
  rw [hn.idxOf_getElem k hk']
  omega

private theorem mem_take_of_idx {l : List (Fin N)} {i : Fin N} {p : ℕ}
    (hi : i ∈ l) (h : l.idxOf i < p) : i ∈ l.take p := by
  have hlt := List.idxOf_lt_length_iff.mpr hi
  exact List.mem_take_iff_getElem.mpr ⟨l.idxOf i, by omega, List.getElem_idxOf hlt⟩

private theorem idx_of_mem_drop {l : List (Fin N)} (hn : l.Nodup) {i : Fin N} {p : ℕ}
    (hi : i ∈ l.drop p) : p ≤ l.idxOf i := by
  obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hi
  rw [hn.idxOf_getElem (p + k) (by omega)]
  omega

theorem ClosedSelection.take (h : ClosedSelection f sel) (p : ℕ) :
    ClosedSelection f (sel.take p) := by
  refine ⟨h.nodup.sublist (List.take_sublist _ _),
    fun i hi => h.fails i (List.mem_of_mem_take hi), fun i k hk hi hik hadj => ?_⟩
  have hk' := mem_take_idx h.nodup hk
  have hc := h.closed i k hk'.1 hi hik hadj
  have hit : i ∈ sel.take p := mem_take_of_idx hc.1 (hc.2.trans hk'.2)
  refine ⟨hit, ?_⟩
  have e : ∀ x ∈ sel.take p, (sel.take p).idxOf x = sel.idxOf x := by
    intro x hx
    conv_rhs => rw [← List.take_append_drop p sel]
    rw [List.idxOf_append_of_mem hx]
  rw [e i hit, e k hk]
  exact hc.2

/-- Another listing of the same moves which respects time on adjacent labels. -/
theorem ClosedSelection.reorder (h : ClosedSelection f sel) {sel' : List (Fin N)}
    (hn : sel'.Nodup) (hmem : ∀ i, i ∈ sel' ↔ i ∈ sel)
    (hord : ∀ i k, i ∈ sel → k ∈ sel → i < k →
      squareAdjacent rules (f i).1 (f k).1 → sel'.idxOf i < sel'.idxOf k) :
    ClosedSelection f sel' := by
  refine ⟨hn, fun i hi => h.fails i ((hmem i).mp hi), fun i k hk hi hik hadj => ?_⟩
  have hk' := (hmem k).mp hk
  have hi' := (h.closed i k hk' hi hik hadj).1
  exact ⟨(hmem i).mpr hi', hord i k hi' hk' hik hadj⟩

/-- Among the moves of a list, none after the last writer in time moves `w`. -/
private theorem tail_not_writes (h : ClosedSelection f sel) {w : X ⊕ Y} {m : Fin N}
    (hm : m ∈ sel) (hmw : Writes (f m) w) (hloc : ∀ j, (rules j).Local)
    (tail : List (Fin N)) (htail : ∀ x ∈ tail, x ∈ sel.drop (sel.idxOf m + 1))
    (hmax : ∀ x ∈ tail, Writes (f x) w → x ≤ m) :
    ∀ a ∈ tail.map f, ¬ Writes a w := by
  intro a ha haw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  have hidx := idx_of_mem_drop h.nodup (htail x hx)
  have hle := hmax x hx haw
  rcases lt_or_eq_of_le hle with hlt | rfl
  · have hadj := squareAdjacent_of_block ((hloc _).1 haw.2) ((hloc _).1 hmw.2)
    have hc := (h.closed x m hm haw.1 hlt hadj).2
    omega
  · omega

/-- The selected moves read the field of the original word on their patches. -/
theorem agree_selected (hloc : ∀ j, (rules j).Local) (h : ClosedSelection f sel)
    (r : Config X n × Config Y n) (i : Fin N) (hi : i ∈ sel) :
    AgreeOn block obsBlock (rules (f i).1).patch
      (runState r ((sel.take (sel.idxOf i)).map f))
      (runState r ((List.ofFn f).take i.val)) := by
  classical
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    intro w hw
    have horig : ∀ k : Fin N, (List.ofFn f).take k.val =
        ((List.finRange N).take k.val).map f := by
      intro k
      rw [List.map_take, List.ofFn_eq_map]
    have hmemO : ∀ k l : Fin N, l ∈ (List.finRange N).take k.val ↔ l < k := by
      intro k l
      constructor
      · intro hl
        obtain ⟨p, hp, rfl⟩ := List.mem_take_iff_getElem.mp hl
        rw [List.getElem_finRange]
        exact Fin.lt_def.mpr (by simp only [Fin.val_cast]; omega)
      · intro hl
        refine List.mem_take_iff_getElem.mpr ⟨l.val, ?_, ?_⟩
        · simp only [List.length_finRange]
          exact lt_min hl l.isLt
        · simp
    let P := sel.take (sel.idxOf i)
    let W : Finset (Fin N) := Finset.univ.filter fun k => k < i ∧ Writes (f k) w
    have hWP : ∀ k, Writes (f k) w → (k ∈ P ↔ k < i) := by
      intro k hk
      have hadj : ∀ l : Fin N, l = i → squareAdjacent rules (f k).1 (f l).1 := by
        rintro l rfl
        exact squareAdjacent_of_block ((hloc _).1 hk.2) hw
      constructor
      · intro hkP
        obtain ⟨hks, hidx⟩ := mem_take_idx h.nodup hkP
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · exact hlt
        · omega
        · have hadj' : squareAdjacent rules (f i).1 (f k).1 :=
            squareAdjacent_of_block hw ((hloc _).1 hk.2)
          have := (h.closed i k hks (h.fails i hi) hgt hadj').2
          omega
      · intro hlt
        have hc := h.closed k i hi hk.1 hlt (hadj i rfl)
        exact mem_take_of_idx hc.1 hc.2
    change joinState (runState r (P.map f)) w = _
    rw [horig i]
    by_cases hW : W.Nonempty
    · let m := W.max' hW
      have hm : m < i ∧ Writes (f m) w := (Finset.mem_filter.mp (W.max'_mem hW)).2
      have hmax : ∀ k, k < i → Writes (f k) w → k ≤ m := fun k hk hkw =>
        W.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hkw⟩)
      have hmP : m ∈ P := (hWP m hm.2).mpr hm.1
      have hms : m ∈ sel := (mem_take_idx h.nodup hmP).1
      have hPn : P.Nodup := h.nodup.sublist (List.take_sublist _ _)
      have hidxm : sel.idxOf m < sel.idxOf i := (mem_take_idx h.nodup hmP).2
      have hPsplit : P = sel.take (sel.idxOf m) ++
          m :: (P.drop (sel.idxOf m + 1)) := by
        have e : P.idxOf m = sel.idxOf m := by
          conv_rhs => rw [← List.take_append_drop (sel.idxOf i) sel]
          exact (List.idxOf_append_of_mem hmP).symm
        have := take_split hmP
        rw [e, show P.take (sel.idxOf m) = sel.take (sel.idxOf m) by
          simp only [P, List.take_take, min_eq_left hidxm.le]] at this
        exact this
      let O := (List.finRange N).take i.val
      have hOm : m ∈ O := (hmemO i m).mpr hm.1
      have hOn : O.Nodup := (List.nodup_finRange N).sublist (List.take_sublist _ _)
      have hOidx : O.idxOf m = m.val := by
        have hmO : m.val < O.length := by
          simp only [O, List.length_take, List.length_finRange]
          exact lt_min hm.1 m.isLt
        have e : getElem O m.val hmO = m := by simp [O]
        have := hOn.idxOf_getElem m.val hmO
        rwa [e] at this
      have hOsplit : O = (List.finRange N).take m.val ++ m :: O.drop (m.val + 1) := by
        have := take_split hOm
        rw [hOidx, show O.take m.val = (List.finRange N).take m.val by
          simp only [O, List.take_take, min_eq_left (Fin.lt_def.mp hm.1).le]] at this
        exact this
      have hPt : ∀ a ∈ (P.drop (sel.idxOf m + 1)).map f, ¬ Writes a w := by
        refine tail_not_writes h hms hm.2 hloc _ (fun x hx => ?_) (fun x hx hxw => ?_)
        · simp only [P, List.drop_take] at hx
          exact List.mem_of_mem_take hx
        · exact hmax x ((hWP x hxw).mp (List.mem_of_mem_drop hx)) hxw
      have hOt : ∀ a ∈ (O.drop (m.val + 1)).map f, ¬ Writes a w := by
        intro a ha haw
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have h1 := idx_of_mem_drop hOn hx
        have hxO : x < i := (hmemO i x).mp (List.mem_of_mem_drop hx)
        have h2 := hmax x hxO haw
        have h3 : O.idxOf x = x.val := by
          have hxl : x.val < O.length := by
            simp only [O, List.length_take, List.length_finRange]
            exact lt_min hxO x.isLt
          have e : getElem O x.val hxl = x := by simp [O]
          have := hOn.idxOf_getElem x.val hxl
          rwa [e] at this
        have := Fin.le_def.mp h2
        omega
      have eP : runState r (P.map f) = runState r ((sel.take (sel.idxOf m)).map f ++
          f m :: (P.drop (sel.idxOf m + 1)).map f) := by
        conv_lhs => rw [hPsplit]
        rw [List.map_append, List.map_cons]
      have eO : runState r (O.map f) = runState r (((List.finRange N).take m.val).map f ++
          f m :: (O.drop (m.val + 1)).map f) := by
        conv_lhs => rw [hOsplit]
        rw [List.map_append, List.map_cons]
      change _ = joinState (runState r (O.map f)) w
      rw [eP, eO, runState_last hloc _ _ _ _ hPt, runState_last hloc _ _ _ _ hOt]
      refine apply_congr hloc _ hm.2 ?_
      have := ih m hm.1 hms
      rwa [horig m] at this
    · have hno : ∀ k, k < i → ¬ Writes (f k) w := fun k hk hkw =>
        hW ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hkw⟩⟩
      rw [runState_of_not_writes hloc, runState_of_not_writes hloc]
      · intro a ha haw
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        exact hno x ((hmemO i x).mp hx) haw
      · intro a ha haw
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        exact hno x ((hWP x haw).mp hx) haw

/-- The value of the composition depends only on the set of selected moves. -/
private theorem value_selected (hloc : ∀ j, (rules j).Local) (h : ClosedSelection f sel)
    (r : Config X n × Config Y n) (w : X ⊕ Y) (m : Fin N) (hm : m ∈ sel)
    (hmw : Writes (f m) w) (hmax : ∀ k ∈ sel, Writes (f k) w → k ≤ m) :
    joinState (runState r (sel.map f)) w =
      joinState (attemptMap (f m) (runState r ((List.ofFn f).take m.val))) w := by
  have htail : ∀ a ∈ (sel.drop (sel.idxOf m + 1)).map f, ¬ Writes a w :=
    tail_not_writes h hm hmw hloc _ (fun _ hx => hx)
      (fun x hx hxw => hmax x (List.mem_of_mem_drop hx) hxw)
  have e : runState r (sel.map f) = runState r ((sel.take (sel.idxOf m)).map f ++
      f m :: (sel.drop (sel.idxOf m + 1)).map f) := by
    conv_lhs => rw [take_split hm]
    rw [List.map_append, List.map_cons]
  rw [e, runState_last hloc _ _ _ _ htail]
  exact apply_congr hloc _ hmw (agree_selected hloc h r m hm)

theorem runState_selected_eq (hloc : ∀ j, (rules j).Local) (h : ClosedSelection f sel)
    {sel' : List (Fin N)} (h' : ClosedSelection f sel') (hmem : ∀ i, i ∈ sel' ↔ i ∈ sel)
    (r : Config X n × Config Y n) :
    runState r (sel'.map f) = runState r (sel.map f) := by
  classical
  refine eq_of_joinState fun w => ?_
  let W : Finset (Fin N) := Finset.univ.filter fun k => k ∈ sel ∧ Writes (f k) w
  by_cases hW : W.Nonempty
  · let m := W.max' hW
    have hm : m ∈ sel ∧ Writes (f m) w := (Finset.mem_filter.mp (W.max'_mem hW)).2
    have hmax : ∀ k ∈ sel, Writes (f k) w → k ≤ m := fun k hk hkw =>
      W.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hkw⟩)
    rw [value_selected hloc h r w m hm.1 hm.2 hmax,
      value_selected hloc h' r w m ((hmem m).mpr hm.1) hm.2
        (fun k hk hkw => hmax k ((hmem k).mp hk) hkw)]
  · have hno : ∀ k ∈ sel, ¬ Writes (f k) w := fun k hk hkw =>
      hW ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hkw⟩⟩
    rw [runState_of_not_writes hloc, runState_of_not_writes hloc]
    · intro a ha haw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact hno x hx haw
    · intro a ha haw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact hno x ((hmem x).mp hx) haw

end SigmaModel.HistoryPrefixEndpoints
