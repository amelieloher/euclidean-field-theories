module

public import SigmaModel.Proofs.Hist.ForcedLast.Local

/-!
# One full valid word, for `HistoryForcedLast.Stmt`
(P2:L1781–1785, L1883–1890, L1903–1914).

The attempt indices, the density with the last successes imposed, the support
and the count bounds of a full valid word.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryForcedLast

noncomputable section

set_option linter.unusedSectionVars false

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

/-- The letter of an attempt. -/
def letter (a : Attempt d.rules) : J × Bool := (a.1, a.2.isSome)

/-- The number of attempts of a label. -/
def labelCount (w : List (Attempt d.rules)) (k : J) : ℕ :=
  w.countP fun a => decide (a.1 = k)

/-- The letters of a greedy run. -/
def Greedy (p : J → ℝ) (P : Finset J) (w : List (Attempt d.rules)) : Prop :=
  Run (neighbours d.rules) p Finset.univ P (w.map letter)

theorem greedy_mem_labels {p : J → ℝ} {w : List (Attempt d.rules)} {P : Finset J}
    (h : Greedy p P w) : ∀ k ∈ P, k ∈ w.map Sigma.fst := by
  induction w generalizing P with
  | nil =>
    have hP : P = ∅ := h
    simp [hP]
  | cons a w ih =>
    intro k hk
    rw [List.map_cons, List.mem_cons]
    by_cases hka : k = a.1
    · exact Or.inl hka
    refine Or.inr (ih h.2.2 k ?_)
    unfold nextSet
    split
    · exact Finset.mem_union_left _ hk
    · exact Finset.mem_erase.2 ⟨hka, hk⟩

theorem greedy_retried {p : J → ℝ} {w : List (Attempt d.rules)} {P : Finset J}
    (h : Greedy p P w) : Retried w := by
  induction w generalizing P with
  | nil => trivial
  | cons a w ih =>
    refine ⟨fun ha k hk => greedy_mem_labels (p := p) h.2.2 k ?_, ih h.2.2⟩
    have e : (letter a).2 = true := ha
    unfold nextSet
    rw [ite_eq_left e]
    exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hk, Finset.mem_univ _⟩)

theorem retried_last_none {a : Attempt d.rules} {w : List (Attempt d.rules)}
    (h : Retried (a :: w)) (ha : a.1 ∉ w.map Sigma.fst) : a.2 = none := by
  cases hm : a.2 with
  | none => rfl
  | some mark =>
    exact absurd (h.1 (by rw [hm]; rfl) a.1 (self_mem_neighbours _)) ha

theorem retried_drop {w : List (Attempt d.rules)} (h : Retried w) (i : ℕ) :
    Retried (w.drop i) := by
  induction w generalizing i with
  | nil => rw [List.drop_nil]; trivial
  | cons a w ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih h.2 i

theorem pairwise_of_countP_le {w : List (Attempt d.rules)} (P : J → Prop)
    (h : ∀ k, P k → labelCount w k ≤ 1) :
    w.Pairwise fun a b => P a.1 → b.1 ≠ a.1 := by
  induction w with
  | nil => exact List.Pairwise.nil
  | cons a w ih =>
    refine List.pairwise_cons.2 ⟨fun b hb ha e => ?_, ih fun k hk => ?_⟩
    · have h1 := h a.1 ha
      unfold labelCount at h1
      rw [List.countP_cons_of_pos (by simp)] at h1
      have : 0 < w.countP fun c => decide (c.1 = a.1) :=
        List.countP_pos_iff.2 ⟨b, hb, decide_eq_true e⟩
      omega
    · refine le_trans ?_ (h k hk)
      unfold labelCount
      rw [List.countP_cons]
      omega

/-! ### Positions -/

theorem labelCount_split (w : List (Attempt d.rules)) (i : ℕ) (hi : i < w.length) :
    labelCount w (getElem w i hi).1 = labelCount (w.take i) (getElem w i hi).1 + 1 +
      labelCount (w.drop (i + 1)) (getElem w i hi).1 := by
  have e : w = w.take i ++ getElem w i hi :: w.drop (i + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  unfold labelCount
  conv_lhs => arg 2; rw [e]
  rw [List.countP_append, List.countP_cons_of_pos (by simp)]
  omega

/-- A position is the last one of its label exactly when the count is reached. -/
theorem last_iff_count (w : List (Attempt d.rules)) (i : ℕ) (hi : i < w.length) :
    (getElem w i hi).1 ∉ (w.drop (i + 1)).map Sigma.fst ↔
      labelCount (w.take i) (getElem w i hi).1 + 1 = labelCount w (getElem w i hi).1 := by
  have h : (getElem w i hi).1 ∉ (w.drop (i + 1)).map Sigma.fst ↔
      labelCount (w.drop (i + 1)) (getElem w i hi).1 = 0 := by
    unfold labelCount
    rw [List.countP_eq_zero, List.mem_map]
    constructor
    · exact fun h b hb e => h ⟨b, hb, of_decide_eq_true e⟩
    · rintro h ⟨b, hb, e⟩
      exact h b hb (decide_eq_true e)
  rw [h, labelCount_split w i hi]
  omega

theorem exists_last_position (w : List (Attempt d.rules)) (k : J) (hk : k ∈ w.map Sigma.fst) :
    ∃ (i : ℕ) (hi : i < w.length), (getElem w i hi).1 = k ∧
      labelCount (w.take i) k + 1 = labelCount w k := by
  induction w with
  | nil => simp at hk
  | cons a w ih =>
    by_cases h : k ∈ w.map Sigma.fst
    · obtain ⟨i, hi, h1, h2⟩ := ih h
      refine ⟨i + 1, Nat.succ_lt_succ hi, h1, ?_⟩
      unfold labelCount at h2 ⊢
      rw [List.take_succ_cons, List.countP_cons, List.countP_cons]
      omega
    · have ha : a.1 = k := by
        rw [List.map_cons, List.mem_cons] at hk
        exact (hk.resolve_right h).symm
      refine ⟨0, Nat.succ_pos _, ha, ?_⟩
      have h0 : labelCount w k = 0 := by
        unfold labelCount
        rw [List.countP_eq_zero]
        exact fun b hb e => h (List.mem_map.2 ⟨b, hb, of_decide_eq_true e⟩)
      unfold labelCount at h0 ⊢
      rw [List.take_zero, List.countP_nil, List.countP_cons_of_pos (by simpa using ha), h0]

theorem length_attempts (g : d.Word) : g.attempts.length = g.1.2.1.val :=
  List.length_ofFn

theorem getElem_attempts (g : d.Word) (i : ℕ) (hi : i < g.attempts.length) :
    getElem g.attempts i hi = g.attempt ⟨i, (length_attempts g) ▸ hi⟩ :=
  List.getElem_ofFn _

theorem index_eq (g : d.Word) (i : Fin g.1.2.1.val) :
    d.index g i = ((g.attempt i).1,
      labelCount (g.attempts.take i.val) (g.attempt i).1 + 1) := by
  unfold StepData.index labelCount
  rw [List.countP_eq_length_filter]

theorem last_iff_labels (g : d.Word) (i : Fin g.1.2.1.val) :
    d.last g i ↔ (g.attempt i).1 ∉ (g.attempts.drop (i.val + 1)).map Sigma.fst := by
  have hlen := length_attempts g
  unfold StepData.last
  rw [List.mem_map]
  constructor
  · rintro h ⟨b, hb, e⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
    rw [List.getElem_drop, getElem_attempts] at e
    refine h _ ?_ e
    exact Fin.lt_def.2 (by dsimp only; omega)
  · intro h j hij e
    have hj : j.val < g.attempts.length := hlen.symm ▸ j.isLt
    have hk : j.val - (i.val + 1) < (g.attempts.drop (i.val + 1)).length := by
      rw [List.length_drop]
      have := Fin.lt_def.1 hij
      omega
    refine h ⟨_, List.getElem_mem hk, ?_⟩
    have e' : i.val + 1 + (j.val - (i.val + 1)) = j.val := by
      have := Fin.lt_def.1 hij
      omega
    rw [List.getElem_drop, getElem_attempts]
    have : (⟨i.val + 1 + (j.val - (i.val + 1)), by omega⟩ : Fin g.1.2.1.val) = j :=
      Fin.ext e'
    rw [this]
    exact e

theorem drop_attempts (g : d.Word) (i : Fin g.1.2.1.val) :
    g.attempts.drop i.val = g.attempt i :: g.attempts.drop (i.val + 1) := by
  have hi : i.val < g.attempts.length := (length_attempts g).symm ▸ i.isLt
  rw [List.drop_eq_getElem_cons hi, getElem_attempts]

/-! ### The products of a word -/

theorem jacobian_eq (g : d.Word) (r : State X Y n) : d.jacobian g r = jacL g.attempts r := by
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_)
    (prod_eq_suffixProd (fun a w => jacOf a (undoL w r)) g.attempt)
  have e : d.preTest g r (i.val + 1) = undoL ((List.ofFn g.attempt).drop (i.val + 1)) r := by
    unfold StepData.preTest undoL
    rfl
  rw [← e]
  unfold jacOf
  cases (g.attempt i).2 <;> rfl

theorem attemptDensity_eq (g : d.Word) (r : State X Y n) (i : Fin g.1.2.1.val) :
    d.attemptDensity g r i = densOf (g.attempt i) (undoL (g.attempts.drop i.val) r) := by
  have e : d.preTest g r i.val = undoL (g.attempts.drop i.val) r := by
    unfold StepData.preTest undoL
    rfl
  rw [← e]
  unfold StepData.attemptDensity densOf
  cases (g.attempt i).2 <;> rfl

theorem nonlast_eq (g : d.Word) (r : State X Y n)
    [∀ i, Decidable (d.last g i)] :
    (∏ i : Fin g.1.2.1.val, if d.last g i then 1 else d.attemptDensity g r i) =
      bareL g.attempts r := by
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) (prod_eq_suffixProd
    (fun a w => if a.1 ∈ w.map Sigma.fst then densOf a (undoL (a :: w) r) else 1) g.attempt)
  change _ = if (g.attempt i).1 ∈ (g.attempts.drop (i.val + 1)).map Sigma.fst then
    densOf (g.attempt i) (undoL (g.attempt i :: g.attempts.drop (i.val + 1)) r) else 1
  rw [← drop_attempts]
  by_cases h : d.last g i
  · rw [ite_eq_left h, ite_eq_right ((last_iff_labels g i).1 h)]
  · rw [ite_eq_right h, ite_eq_left (not_not.1 fun hm => h ((last_iff_labels g i).2 hm))]
    exact attemptDensity_eq g r i

/-! ### Imposed last successes -/

/-- Attempts are reached and last at exactly the requested indices. -/
theorem lastReached_iff (g : d.Word)
    (hret : Retried g.attempts) (hall : ∀ k, k ∈ g.attempts.map Sigma.fst)
    (L : Finset J) {K : ℕ} (a : L → Fin K) :
    d.lastReached (forcedIndices a) g ↔
      ∀ j : L, (a j).val + 1 = labelCount g.attempts j.val := by
  have hlen := length_attempts g
  constructor
  · intro h j
    obtain ⟨i, hi, hl, _⟩ := h (j.val, (a j).val + 1)
      (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
    rw [index_eq, Prod.mk.injEq] at hi
    have hi' : i.val < g.attempts.length := hlen.symm ▸ i.isLt
    have e : (getElem g.attempts i.val hi').1 = (g.attempt i).1 := by
      rw [getElem_attempts]
    have h1 := (last_iff_count g.attempts i.val hi').1 (e ▸ (last_iff_labels g i).1 hl)
    rw [e, hi.1] at h1
    rw [← h1, ← hi.2, hi.1]
  · intro h q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨i, hi, h1, h2⟩ := exists_last_position g.attempts j.val (hall _)
    let i' : Fin g.1.2.1.val := ⟨i, hlen ▸ hi⟩
    have e : g.attempt i' = getElem g.attempts i hi := (getElem_attempts g i hi).symm
    have hl : d.last g i' := by
      rw [last_iff_labels, e]
      refine (last_iff_count g.attempts i hi).2 ?_
      rw [h1]
      exact h2
    refine ⟨i', ?_, hl, ?_⟩
    · rw [index_eq, e, h1, Prod.mk.injEq]
      exact ⟨rfl, h2.trans (h j).symm⟩
    · have hs := retried_drop hret i'.val
      rw [drop_attempts] at hs
      rw [retried_last_none hs ((last_iff_labels g i').1 hl)]
      rfl

theorem mem_forced_iff (g : d.Word) {L : Finset J} {K : ℕ} (a : L → Fin K)
    (h : ∀ j : L, (a j).val + 1 = labelCount g.attempts j.val) (i : Fin g.1.2.1.val) :
    d.index g i ∈ forcedIndices a ↔ (g.attempt i).1 ∈ L ∧ d.last g i := by
  have hi : i.val < g.attempts.length := (length_attempts g).symm ▸ i.isLt
  have e : (getElem g.attempts i.val hi).1 = (g.attempt i).1 := by
    rw [getElem_attempts]
  have hl : d.last g i ↔ labelCount (g.attempts.take i.val) (g.attempt i).1 + 1 =
      labelCount g.attempts (g.attempt i).1 := by
    rw [last_iff_labels, ← e]
    exact last_iff_count g.attempts i.val hi
  rw [index_eq]
  unfold forcedIndices
  rw [Finset.mem_image, hl]
  constructor
  · rintro ⟨j, _, hj⟩
    rw [Prod.mk.injEq] at hj
    refine ⟨hj.1 ▸ j.2, ?_⟩
    rw [← hj.2, ← hj.1]
    exact h j
  · rintro ⟨hm, hc⟩
    refine ⟨⟨(g.attempt i).1, hm⟩, Finset.mem_univ _, ?_⟩
    rw [Prod.mk.injEq]
    exact ⟨rfl, (h ⟨_, hm⟩).trans hc.symm⟩

/-- The density with the last successes on `L` imposed, read from the final state. -/
theorem forwardDensity_eq (hloc : ∀ j, (d.rules j).Local) (g : d.Word)
    (hret : Retried g.attempts) (hall : ∀ k, k ∈ g.attempts.map Sigma.fst)
    (L : Finset J) {K : ℕ} (a : L → Fin K)
    (h : ∀ j : L, (a j).val + 1 = labelCount g.attempts j.val) (r : State X Y n) :
    d.forwardDensity (forcedIndices a) (undoL g.attempts r) g =
      bareL g.attempts r * ∏ j ∈ Finset.univ \ L, (d.rules j).pass r := by
  classical
  let q : J → ℝ := fun k => if k ∈ L then 1 else (d.rules k).pass r
  have hq : ∏ j ∈ Finset.univ \ L, (d.rules j).pass r =
      ∏ k ∈ (g.attempts.map Sigma.fst).toFinset, q k := by
    have e : (g.attempts.map Sigma.fst).toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun k => List.mem_toFinset.2 (hall k)
    rw [e, Finset.sdiff_eq_filter, Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [q, ite_not]
  rw [hq, ← suffixProd_last q r hret,
    show g.attempts = List.ofFn g.attempt from rfl, ← prod_eq_suffixProd]
  unfold StepData.forwardDensity
  refine Finset.prod_congr rfl fun i _ => ?_
  have hd : (List.ofFn g.attempt).drop (i.val + 1) = g.attempts.drop (i.val + 1) := rfl
  have hw : List.ofFn g.attempt = g.attempts := rfl
  rw [hd, hw, ← drop_attempts, runState_take_undoL]
  have hs := retried_drop hret i.val
  rw [drop_attempts] at hs
  dsimp only
  by_cases hl : d.last g i
  · have hn := (last_iff_labels g i).1 hl
    have hsucc := last_success (r := r) hloc hs hn
    rw [← drop_attempts] at hsucc
    rw [ite_eq_right hn]
    by_cases hL : (g.attempt i).1 ∈ L
    · rw [ite_eq_left ((mem_forced_iff g a h i).2 ⟨hL, hl⟩), hsucc.1]
      exact (ite_eq_left hL).symm
    · rw [ite_eq_right fun hm => hL ((mem_forced_iff g a h i).1 hm).1, hsucc.1]
      refine Eq.trans ?_ (ite_eq_right hL).symm
      rw [← hsucc.2]
      unfold densOf
      rw [hsucc.1]
  · have hn : (g.attempt i).1 ∈ (g.attempts.drop (i.val + 1)).map Sigma.fst :=
      not_not.1 fun hm => hl ((last_iff_labels g i).2 hm)
    rw [ite_eq_right fun hm => hl ((mem_forced_iff g a h i).1 hm).2, ite_eq_left hn]
    unfold densOf
    cases (g.attempt i).2 <;> rfl

/-! ### Counts and support -/

theorem countP_le_sum {α κ : Type*} (w : List α) (p : α → Bool) (q : κ → α → Bool)
    (S : Finset κ) (h : ∀ a ∈ w, p a = true → ∃ k ∈ S, q k a = true) :
    w.countP p ≤ ∑ k ∈ S, w.countP (q k) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.countP_cons, Finset.sum_add_distrib]
    refine Nat.add_le_add ih ?_
    by_cases hp : p a = true
    · obtain ⟨k, hk, hq⟩ := h a List.mem_cons_self hp
      rw [ite_eq_left hp]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk)
      rw [ite_eq_left hq]
    · rw [ite_eq_right hp]
      exact Nat.zero_le _

/-- Failures with a moving set at one site are bounded, in every supported word. -/
def CountBound (C : ℝ) (w : List (Attempt d.rules)) : Prop :=
  ∀ x, ((w.filter fun a => a.2.isSome && x ∈ (d.rules a.1).moving).length : ℝ) ≤ C

theorem labelCount_le {p : J → ℝ} {w : List (Attempt d.rules)} (hg : Greedy p Finset.univ w)
    {C : ℝ} {K : ℕ} (hC : 0 ≤ C) (hb : CountBound C w)
    (hmov : ∀ j, (d.rules j).moving.Nonempty)
    (hK : ∀ j, 1 + C * ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ) ≤ K)
    (j : J) : labelCount w j ≤ K := by
  have h1 := run_count_le (self_mem_neighbours (rules := d.rules)) j hg
  rw [ite_eq_left (Finset.mem_univ j), List.countP_map, List.countP_map] at h1
  have h2 := countP_le_sum w (fun a => a.2.isSome && decide (j ∈ neighbours d.rules a.1))
    (fun k a => a.2.isSome && decide (a.1 = k)) (neighbours d.rules j) (fun a _ h => by
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨a.1, neighbours_symm h.2, by simp [h.1]⟩)
  have h3 : ∀ k, ((w.countP fun a => a.2.isSome && decide (a.1 = k) : ℕ) : ℝ) ≤ C := by
    intro k
    obtain ⟨x, hx⟩ := hmov k
    refine le_trans (Nat.cast_le.2 ?_) (hb x)
    rw [← List.countP_eq_length_filter]
    refine List.countP_mono_left fun a _ h => ?_
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    simp [h.1, h.2, hx]
  have h4 : (labelCount w j : ℝ) ≤ 1 + ∑ k ∈ neighbours d.rules j,
      ((w.countP fun a => a.2.isSome && decide (a.1 = k) : ℕ) : ℝ) := by
    have : labelCount w j ≤ 1 + ∑ k ∈ neighbours d.rules j,
        w.countP fun a => a.2.isSome && decide (a.1 = k) := h1.trans (Nat.add_le_add_left h2 1)
    exact_mod_cast this
  have h5 : ∑ k ∈ neighbours d.rules j,
      ((w.countP fun a => a.2.isSome && decide (a.1 = k) : ℕ) : ℝ) ≤
      C * ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => (h3 k).trans ?_
    refine le_mul_of_one_le_right hC ?_
    exact_mod_cast (hmov k).card_pos
  have := h4.trans (add_le_add le_rfl h5)
  exact_mod_cast this.trans (hK j)

theorem failureCount_le {C : ℝ} {w : List (Attempt d.rules)} (hb : CountBound C w)
    (hmov : ∀ j, (d.rules j).moving.Nonempty) :
    ((w.countP fun a => a.2.isSome : ℕ) : ℝ) ≤ C * Fintype.card (Site R R) := by
  have h := countP_le_sum w (fun a => a.2.isSome)
    (fun x a => a.2.isSome && decide (x ∈ (d.rules a.1).moving)) Finset.univ (fun a _ h => by
      obtain ⟨x, hx⟩ := hmov a.1
      exact ⟨x, Finset.mem_univ _, by simp [h, hx]⟩)
  refine (Nat.cast_le.2 h).trans ?_
  rw [Nat.cast_sum]
  have h2 : ∑ x : Site R R,
      ((w.countP fun a => a.2.isSome && decide (x ∈ (d.rules a.1).moving) : ℕ) : ℝ) ≤
      ∑ _x : Site R R, C := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [List.countP_eq_length_filter]
    exact hb x
  refine h2.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-! ### Positivity -/

theorem densOf_nonneg (hn : ∀ j, (d.rules j).Normalized) (a : Attempt d.rules)
    (s : State X Y n) : 0 ≤ densOf a s := by
  unfold densOf
  split
  · exact ((hn a.1).2.2.2.2.2.2.2.1 s).1
  · exact (hn a.1).2.2.2.2.2.2.2.2.1 _

theorem bareL_nonneg (hn : ∀ j, (d.rules j).Normalized) (w : List (Attempt d.rules))
    (r : State X Y n) : 0 ≤ bareL w r := by
  refine suffixProd_nonneg _ (fun a v => ?_) w
  split
  · exact densOf_nonneg hn _ _
  · exact zero_le_one

theorem bareL_drop_ne_zero {w : List (Attempt d.rules)} {r : State X Y n} (h : bareL w r ≠ 0)
    (k : ℕ) : bareL (w.drop k) r ≠ 0 := by
  induction w generalizing k with
  | nil => rwa [List.drop_nil]
  | cons a w ih =>
    cases k with
    | zero => exact h
    | succ k => exact ih (right_ne_zero_of_mul h) k

/-- A word whose non-last densities do not vanish is supported. -/
theorem supported_of_bare {w : List (Attempt d.rules)} {r : State X Y n}
    (hn : ∀ j, (d.rules j).Normalized) (hret : Retried w) (h : bareL w r ≠ 0) :
    SupportedWord (undoL w r) w := by
  intro k
  have hk := bareL_drop_ne_zero h k.val
  have hr := retried_drop hret k.val
  rw [List.drop_eq_getElem_cons k.isLt] at hk hr
  change Supported (getElem w k.val k.isLt) (runState (undoL w r) (w.take k.val))
  have e : runState (undoL w r) (w.take k.val) =
      undoL (getElem w k.val k.isLt :: w.drop (k.val + 1)) r := by
    rw [runState_take_undoL, List.drop_eq_getElem_cons k.isLt]
  rw [e]
  have h0 := left_ne_zero_of_mul hk
  revert h0 hr
  generalize getElem w k.val k.isLt = a
  generalize w.drop (k.val + 1) = v
  intro hr h0
  have key : ∀ s, (a.2.isSome = true → 0 < densOf a s) → Supported a s := by
    intro s
    obtain ⟨j, m⟩ := a
    cases m with
    | none => exact fun _ => trivial
    | some mark => exact fun h => subset_closure (h rfl)
  refine key _ fun hs => ?_
  have hmem : a.1 ∈ v.map Sigma.fst := hr.1 hs a.1 (self_mem_neighbours _)
  dsimp only at h0
  rw [ite_eq_left hmem] at h0
  exact lt_of_le_of_ne (densOf_nonneg hn a (undoL (a :: v) r)) (Ne.symm h0)

end

end SigmaModel.HistoryForcedLast
