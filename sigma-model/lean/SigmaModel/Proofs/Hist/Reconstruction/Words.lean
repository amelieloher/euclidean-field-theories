module

public import SigmaModel.Proofs.Hist.Reconstruction.Schedule
public import Mathlib.Data.List.FinRange

/-!
# Words as schedules (P2:L1781–1785, L1823–1837)

A valid word is a word with priorities in the unit interval, with flags that agree with its
marks, and whose labels and flags form a complete schedule. A word is built from a list of
attempts, and it is determined by its labels, attempts and priorities.
-/

@[expose] public section

namespace SigmaModel.HistorySupportedReconstruction

open Compact Hist

variable {X Y B J : Type} [DecidableEq B] [LinearOrder J] {n : ℕ} {block : X → B}
  {obs : Y → B} {rules : J → MoveRule X Y B block obs n} {budget : ℕ}

/-- The label and the success flag of an attempt; `true` marks a failure. -/
def tag (a : Attempt rules) : J × Bool := (a.1, a.2.isSome)

/-- The flags of the shape agree with the marks. -/
def Flags (g : Hist.Word rules (budget := budget)) : Prop :=
  ∀ i, (g.attempt i).2.isSome = (g.1.2.2 i).2

omit [LinearOrder J] in
theorem length_attempts (g : Hist.Word rules (budget := budget)) :
    g.attempts.length = g.1.2.1.val := List.length_ofFn

omit [LinearOrder J] in
theorem tags_eq {g : Hist.Word rules (budget := budget)} (h : Flags g) :
    g.attempts.map tag = List.ofFn g.1.2.2 := by
  unfold Hist.Word.attempts
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => Prod.ext rfl (h i))

theorem pending_eq [Fintype J] (g : Hist.Word rules (budget := budget)) (k : ℕ) :
    g.pending k = ((g.attempts.map tag).take k).foldl
      (step fun j => neighbours rules j ∩ g.1.1) g.1.1 := by
  rw [← List.map_take, List.foldl_map]
  unfold Hist.Word.pending
  congr 1
  funext A a
  obtain ⟨j, m⟩ := a
  cases m <;> rfl

theorem valid_iff [Fintype J] (g : Hist.Word rules (budget := budget)) :
    g.Valid ↔ (∀ j ∈ g.1.1, 0 ≤ g.priority j ∧ g.priority j ≤ 1) ∧ Flags g ∧
      Sched (fun j => neighbours rules j ∩ g.1.1) g.priority g.1.1 (g.attempts.map tag) := by
  have hlen : (g.attempts.map tag).length = g.1.2.1.val := by
    rw [List.length_map, length_attempts]
  have hget : ∀ i (hi : i < g.1.2.1.val),
      (getElem (g.attempts.map tag) i (hlen ▸ hi)).1 = (g.attempt ⟨i, hi⟩).1 := by
    intro i hi
    simp [Hist.Word.attempts, tag]
  have hend : g.pending g.1.2.1.val =
      (g.attempts.map tag).foldl (step fun j => neighbours rules j ∩ g.1.1) g.1.1 := by
    rw [pending_eq, List.take_of_length_le hlen.le]
  unfold Hist.Word.Valid
  rw [sched_iff, hend]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (h1 i).2.1, fun i hi => ?_, h2⟩
    have hi' : i < g.1.2.1.val := hlen ▸ hi
    have h := h1 ⟨i, hi'⟩
    simp only [← pending_eq]
    rw [hget i hi']
    exact ⟨h.1, fun k hk => (key_le_iff _ _).2 (h.2.2 k hk)⟩
  · rintro ⟨hf, h1, h2⟩
    refine ⟨fun i => ?_, h2⟩
    have h := h1 i.val (by rw [hlen]; exact i.isLt)
    simp only [← pending_eq] at h
    rw [hget i.val i.isLt] at h
    exact ⟨h.1, hf i, fun k hk => (key_le_iff _ _).1 (h.2 k hk)⟩

theorem mem_failures {g : Hist.Word rules (budget := budget)} (h : Flags g) (j : J) :
    j ∈ g.1.failures ↔ ∃ a ∈ g.attempts, a.1 = j ∧ a.2.isSome = true := by
  unfold Shape.failures Hist.Word.attempts
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi, hj⟩
    exact ⟨g.attempt i, ⟨i, rfl⟩, hj, (h i).trans hi⟩
  · rintro ⟨a, ⟨i, rfl⟩, hj, hs⟩
    exact ⟨i, (h i).symm.trans hs, hj⟩

/-! ### A word from a list of attempts -/

omit [LinearOrder J] in
/-- The word with label set `S`, priorities `p` and attempts `l`. -/
def wordOf (S : Finset J) (p : J → ℝ) (l : List (Attempt rules)) (h : l.length ≤ budget) :
    Hist.Word rules (budget := budget) :=
  ⟨(S, ⟨⟨l.length, Nat.lt_succ_of_le h⟩, fun i => ((l.get i).1, (l.get i).2.isSome)⟩),
    fun j => p j, fun i => (l.get i).2.elim (Sum.inl ()) Sum.inr⟩

omit [LinearOrder J] in
theorem attempts_wordOf (S : Finset J) (p : J → ℝ) (l : List (Attempt rules))
    (h : l.length ≤ budget) : (wordOf S p l h).attempts = l := by
  refine Eq.trans ?_ (List.ofFn_get l)
  refine congrArg List.ofFn (funext fun i => ?_)
  change (⟨(l.get i).1, ((l.get i).2.elim (Sum.inl ()) Sum.inr).getRight?⟩ :
    Attempt rules) = l.get i
  generalize l.get i = a
  obtain ⟨j, m⟩ := a
  cases m <;> rfl

omit [LinearOrder J] in
theorem flags_wordOf (S : Finset J) (p : J → ℝ) (l : List (Attempt rules))
    (h : l.length ≤ budget) : Flags (wordOf S p l h) := by
  intro i
  change (((l.get i).2.elim (Sum.inl ()) Sum.inr).getRight?).isSome = (l.get i).2.isSome
  generalize l.get i = a
  obtain ⟨j, m⟩ := a
  cases m <;> rfl

theorem priority_wordOf {S : Finset J} (p : J → ℝ) (l : List (Attempt rules))
    (h : l.length ≤ budget) {j : J} (hj : j ∈ S) : (wordOf S p l h).priority j = p j :=
  dite_eq_left hj

/-- A word is determined by its labels, attempts, flags and priorities. -/
theorem word_ext {g h : Hist.Word rules (budget := budget)} (hS : g.1.1 = h.1.1)
    (ha : g.attempts = h.attempts) (hg : Flags g) (hh : Flags h)
    (hp : ∀ j ∈ g.1.1, g.priority j = h.priority j) : g = h := by
  have hm : g.1.2.1 = h.1.2.1 := by
    apply Fin.ext
    rw [← length_attempts, ← length_attempts, ha]
  obtain ⟨⟨S, m, f⟩, p, e⟩ := g
  obtain ⟨⟨S', m', f'⟩, p', e'⟩ := h
  dsimp only at hS hm
  subst S' m'
  have hatt := congrFun (List.ofFn_inj.1 ha)
  have hf : f = f' := by
    funext i
    refine Prod.ext (Sigma.mk.inj_iff.1 (hatt i)).1 ?_
    exact (hg i).symm.trans ((congrArg (fun a : Attempt rules => a.2.isSome) (hatt i)).trans
      (hh i))
  subst f'
  have hpp : p = p' := by
    funext ⟨j, hj⟩
    have := hp j hj
    unfold Hist.Word.priority at this
    rwa [dite_eq_left hj, dite_eq_left hj] at this
  have hee : e = e' := by
    funext i
    have h2 : (e i).getRight? = (e' i).getRight? := eq_of_heq (Sigma.mk.inj_iff.1 (hatt i)).2
    revert h2
    generalize e i = x
    generalize e' i = y
    intro h2
    cases x <;> cases y <;> simp_all
  rw [hpp, hee]

/-! ### Restriction -/

/-- The positions of a word whose labels lie in `A`. -/
def positions (g : Hist.Word rules (budget := budget)) (A : Finset J) :
    List (Fin g.1.2.1.val) :=
  (List.finRange g.1.2.1.val).filter fun i => decide ((g.attempt i).1 ∈ A)

theorem attempts_restrict (g : Hist.Word rules (budget := budget)) (A : Finset J) :
    (g.restrict A).attempts = g.attempts.filter fun a => decide (a.1 ∈ A) := by
  change List.ofFn (fun i : Fin (positions g A).length => g.attempt ((positions g A).get i)) = _
  have h1 : List.ofFn (fun i : Fin (positions g A).length => g.attempt ((positions g A).get i))
      = (positions g A).map g.attempt := by
    conv_rhs => rw [← List.ofFn_get (positions g A), List.map_ofFn]
    rfl
  rw [h1]
  unfold Hist.Word.attempts
  rw [List.ofFn_eq_map, List.filter_map]
  rfl

theorem flags_restrict {g : Hist.Word rules (budget := budget)} (h : Flags g) (A : Finset J) :
    Flags (g.restrict A) :=
  fun i => h ((positions g A).get i)

theorem priority_restrict (g : Hist.Word rules (budget := budget)) {A : Finset J} {j : J}
    (hj : j ∈ A) : (g.restrict A).priority j = g.priority j :=
  dite_eq_left hj

end SigmaModel.HistorySupportedReconstruction
