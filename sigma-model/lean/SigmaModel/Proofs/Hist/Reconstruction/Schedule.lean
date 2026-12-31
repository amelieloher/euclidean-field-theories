module

public import SigmaModel.Defs.Hist.Words
public import Mathlib.Data.Prod.Lex
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The priority schedule of a labelled word (P2:L1823–1837)

The schedule of a word, read on the labels and success flags of its attempts: at each
attempt the pending label of least priority (ties by label) is attempted. Two schedules on
disjoint label sets interleave by priority, and the number of attempts at a label is at
most one plus the number of failures at its neighbours.
-/

@[expose] public section

namespace SigmaModel.HistorySupportedReconstruction

variable {J : Type*} [LinearOrder J]

/-- The pending set after an attempt. -/
def step (nb : J → Finset J) (A : Finset J) (a : J × Bool) : Finset J :=
  if a.2 then A ∪ nb a.1 else A.erase a.1

/-- The priority of a label, ties resolved by the label. -/
def key (p : J → ℝ) (j : J) : ℝ ×ₗ J := toLex (p j, j)

/-- `l` is the complete schedule from the pending set `A`; `true` marks a failure. -/
def Sched (nb : J → Finset J) (p : J → ℝ) : Finset J → List (J × Bool) → Prop
  | A, [] => A = ∅
  | A, a :: l => a.1 ∈ A ∧ (∀ k ∈ A, key p a.1 ≤ key p k) ∧ Sched nb p (step nb A a) l

/-- Order of two attempts by the priority of their labels. -/
noncomputable def leKey (p : J → ℝ) (a b : J × Bool) : Bool := decide (key p a.1 ≤ key p b.1)

variable {nb : J → Finset J} {p : J → ℝ}

theorem key_le_iff (j k : J) : key p j ≤ key p k ↔ p j < p k ∨ p j = p k ∧ j ≤ k :=
  Prod.Lex.toLex_le_toLex

omit [LinearOrder J] in
theorem key_injective {j k : J} (h : key p j = key p k) : j = k :=
  (Prod.ext_iff.1 (toLex.injective h)).2

theorem sched_empty {l : List (J × Bool)} (h : Sched nb p ∅ l) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => exact absurd h.1 (Finset.notMem_empty _)

theorem sched_mem {A : Finset J} {l : List (J × Bool)} (h : Sched nb p A l) {j : J}
    (hj : j ∈ A) : ∃ b ∈ l, b.1 = j := by
  induction l generalizing A with
  | nil => exact absurd ((show A = ∅ from h) ▸ hj) (Finset.notMem_empty _)
  | cons a l ih =>
    by_cases ha : a.1 = j
    · exact ⟨a, List.mem_cons_self, ha⟩
    have hj' : j ∈ step nb A a := by
      unfold step
      split
      · exact Finset.mem_union_left _ hj
      · exact Finset.mem_erase.2 ⟨Ne.symm ha, hj⟩
    obtain ⟨b, hb, hbj⟩ := ih h.2.2 hj'
    exact ⟨b, List.mem_cons_of_mem _ hb, hbj⟩

theorem sched_drop {A : Finset J} {l₁ l₂ : List (J × Bool)} (h : Sched nb p A (l₁ ++ l₂)) :
    Sched nb p (l₁.foldl (step nb) A) l₂ := by
  induction l₁ generalizing A with
  | nil => exact h
  | cons a l ih => exact ih h.2.2

theorem sched_iff (A : Finset J) (l : List (J × Bool)) :
    Sched nb p A l ↔
      (∀ i (hi : i < l.length), (getElem l i hi).1 ∈ (l.take i).foldl (step nb) A ∧
        ∀ k ∈ (l.take i).foldl (step nb) A, key p (getElem l i hi).1 ≤ key p k) ∧
      l.foldl (step nb) A = ∅ := by
  induction l generalizing A with
  | nil => simp [Sched]
  | cons a l ih =>
    change (a.1 ∈ A ∧ (∀ k ∈ A, key p a.1 ≤ key p k) ∧ Sched nb p (step nb A a) l) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun i hi => ?_, h4⟩
      cases i with
      | zero => exact ⟨h1, h2⟩
      | succ i => exact h3 i (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨h1, h2⟩
      have h0 := h1 0 (Nat.succ_pos _)
      exact ⟨h0.1, h0.2, fun i hi => h1 (i + 1) (Nat.succ_lt_succ hi), h2⟩

theorem sched_congr_nb {nb' : J → Finset J} {A : Finset J} {l : List (J × Bool)}
    (h : ∀ a ∈ l, a.2 = true → nb a.1 = nb' a.1) : Sched nb p A l ↔ Sched nb' p A l := by
  induction l generalizing A with
  | nil => exact Iff.rfl
  | cons a l ih =>
    have hstep : step nb A a = step nb' A a := by
      unfold step
      split
      · rw [h a List.mem_cons_self (by assumption)]
      · rfl
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [hstep, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem step_subset {A S : Finset J} {a : J × Bool} (hA : A ⊆ S)
    (ha : a.2 = true → nb a.1 ⊆ S) : step nb A a ⊆ S := by
  unfold step
  split
  · exact Finset.union_subset hA (ha (by assumption))
  · exact (Finset.erase_subset _ _).trans hA

theorem sched_label_mem {A S : Finset J} {l : List (J × Bool)} (h : Sched nb p A l)
    (hA : A ⊆ S) (hl : ∀ a ∈ l, a.2 = true → nb a.1 ⊆ S) : ∀ a ∈ l, a.1 ∈ S := by
  induction l generalizing A with
  | nil => exact fun a ha => absurd ha List.not_mem_nil
  | cons b l ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hA h.1
    · exact ih h.2.2 (step_subset hA (hl b List.mem_cons_self))
        (fun c hc => hl c (List.mem_cons_of_mem _ hc)) a ha

theorem sched_congr_p {p' : J → ℝ} {S : Finset J} (hp : ∀ j ∈ S, p j = p' j) {A : Finset J}
    (hA : A ⊆ S) {l : List (J × Bool)} (hl : ∀ a ∈ l, a.2 = true → nb a.1 ⊆ S)
    (h : Sched nb p A l) : Sched nb p' A l := by
  induction l generalizing A with
  | nil => exact h
  | cons a l ih =>
    have hk : ∀ j ∈ A, key p' j = key p j := fun j hj => by
      simp only [key, hp j (hA hj)]
    refine ⟨h.1, fun k hk' => ?_, ih (step_subset hA (hl a List.mem_cons_self))
      (fun b hb => hl b (List.mem_cons_of_mem _ hb)) h.2.2⟩
    rw [hk _ h.1, hk _ hk']
    exact h.2.1 k hk'

/-- Schedules on disjoint closed label sets interleave by priority. -/
theorem sched_merge {S₁ S₂ : Finset J} (hS : Disjoint S₁ S₂) {l₁ l₂ : List (J × Bool)}
    (h₁ : ∀ a ∈ l₁, a.2 = true → nb a.1 ⊆ S₁) (h₂ : ∀ a ∈ l₂, a.2 = true → nb a.1 ⊆ S₂)
    {A₁ A₂ : Finset J} (hA₁ : A₁ ⊆ S₁) (hA₂ : A₂ ⊆ S₂) (s₁ : Sched nb p A₁ l₁)
    (s₂ : Sched nb p A₂ l₂) : Sched nb p (A₁ ∪ A₂) (l₁.merge l₂ (leKey p)) := by
  induction l₁ generalizing l₂ A₁ A₂ with
  | nil =>
    rw [List.nil_merge, show A₁ = ∅ from s₁, Finset.empty_union]
    exact s₂
  | cons a l₁ ih₁ =>
    induction l₂ generalizing A₁ A₂ with
    | nil =>
      rw [List.merge_right, show A₂ = ∅ from s₂, Finset.union_empty]
      exact s₁
    | cons b l₂ ih₂ =>
      rw [List.cons_merge_cons]
      split
      case isTrue hab =>
        have hab' : key p a.1 ≤ key p b.1 := of_decide_eq_true hab
        have haA : a.1 ∉ A₂ := fun h =>
          Finset.disjoint_left.1 hS (hA₁ s₁.1) (hA₂ h)
        have hstep : step nb (A₁ ∪ A₂) a = step nb A₁ a ∪ A₂ := by
          unfold step
          split
          · exact Finset.union_right_comm _ _ _
          · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem haA]
        refine ⟨Finset.mem_union_left _ s₁.1, fun k hk => ?_, ?_⟩
        · rcases Finset.mem_union.1 hk with hk | hk
          · exact s₁.2.1 k hk
          · exact hab'.trans (s₂.2.1 k hk)
        · rw [hstep]
          exact ih₁ (fun c hc => h₁ c (List.mem_cons_of_mem _ hc)) h₂
            (step_subset hA₁ (h₁ a List.mem_cons_self)) hA₂ s₁.2.2 s₂
      case isFalse hab =>
        have hab' : key p b.1 ≤ key p a.1 :=
          le_of_lt (not_le.1 fun h => hab (decide_eq_true h))
        have hbA : b.1 ∉ A₁ := fun h =>
          Finset.disjoint_left.1 hS (hA₁ h) (hA₂ s₂.1)
        have hstep : step nb (A₁ ∪ A₂) b = A₁ ∪ step nb A₂ b := by
          unfold step
          split
          · exact Finset.union_assoc _ _ _
          · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hbA]
        refine ⟨Finset.mem_union_right _ s₂.1, fun k hk => ?_, ?_⟩
        · rcases Finset.mem_union.1 hk with hk | hk
          · exact hab'.trans (s₁.2.1 k hk)
          · exact s₂.2.1 k hk
        · rw [hstep]
          exact ih₂ (fun c hc => h₂ c (List.mem_cons_of_mem _ hc)) hA₁
            (step_subset hA₂ (h₂ b List.mem_cons_self)) s₁ s₂.2.2

/-! ### Counting attempts -/

theorem sched_count {A : Finset J} {l : List (J × Bool)} (h : Sched nb p A l)
    (hself : ∀ a ∈ l, a.2 = true → a.1 ∈ nb a.1) (j : J) :
    l.countP (fun a => decide (a.1 = j)) ≤
      (if j ∈ A then 1 else 0) + l.countP (fun a => a.2 && decide (j ∈ nb a.1)) := by
  induction l generalizing A with
  | nil => simp
  | cons a l ih =>
    have hi := ih h.2.2 fun b hb => hself b (List.mem_cons_of_mem _ hb)
    have haa := hself a List.mem_cons_self
    obtain ⟨k, f⟩ := a
    have hk : k ∈ A := h.1
    have hle : (if j ∈ step nb A (k, f) then 1 else 0) ≤ (1 : ℕ) := by split <;> omega
    simp only [List.countP_cons]
    cases f with
    | true =>
      by_cases hj : j ∈ nb k
      · by_cases hkj : k = j
        · subst hkj
          simp only [decide_true, ite_true, hk, hj, Bool.and_self]
          omega
        · simp only [hkj, decide_false, hj, decide_true, Bool.and_self, ite_true,
            Bool.false_eq_true, ite_false]
          omega
      · have hkj : k ≠ j := fun e => hj (e ▸ haa rfl)
        have hstep : j ∈ step nb A (k, true) ↔ j ∈ A := by simp [step, hj]
        simp only [hstep] at hi
        simpa [hkj, hj] using hi
    | false =>
      by_cases hkj : k = j
      · subst hkj
        have hstep : k ∉ step nb A (k, false) := by simp [step]
        rw [ite_eq_right hstep] at hi
        simp only [decide_true, ite_true, hk, Bool.false_and, Bool.false_eq_true, ite_false]
        omega
      · have hstep : j ∈ step nb A (k, false) ↔ j ∈ A := by
          simp [step, Ne.symm hkj]
        simp only [hstep] at hi
        simpa [hkj] using hi

theorem sum_countP_eq [Fintype J] (l : List (J × Bool)) :
    ∑ j, l.countP (fun a => decide (a.1 = j)) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, ih, decide_eq_true_eq,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, List.length_cons]

theorem countP_mem_eq (s : Finset J) (l : List (J × Bool)) :
    l.countP (fun a => a.2 && decide (a.1 ∈ s)) =
      ∑ k ∈ s, l.countP (fun a => a.2 && decide (a.1 = k)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨j, f⟩ := a
    simp only [List.countP_cons, Finset.sum_add_distrib, ih]
    cases f <;> simp

/-- The attempt budget: one attempt per label and one per failure at a neighbour. -/
theorem sched_length_le [Fintype J] {l : List (J × Bool)} (h : Sched nb p Finset.univ l)
    (hself : ∀ j, j ∈ nb j) (hsym : ∀ j k, j ∈ nb k ↔ k ∈ nb j) {C : ℝ} (hC : 0 ≤ C)
    (w : J → ℕ) (hw : ∀ j, 1 ≤ w j)
    (hfail : ∀ k, (l.countP (fun a => a.2 && decide (a.1 = k)) : ℝ) ≤ C) :
    (l.length : ℝ) ≤ ∑ j, (1 + C * ∑ k ∈ nb j, (w k : ℝ)) := by
  rw [← sum_countP_eq l, Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := sched_count h (fun a _ _ => hself a.1) j
  rw [ite_eq_left (Finset.mem_univ j)] at h1
  have h2 : l.countP (fun a => a.2 && decide (j ∈ nb a.1)) =
      ∑ k ∈ nb j, l.countP (fun a => a.2 && decide (a.1 = k)) := by
    rw [← countP_mem_eq]
    exact List.countP_congr fun a _ => by simp [hsym j a.1]
  rw [h2] at h1
  have h3 : (l.countP (fun a => decide (a.1 = j)) : ℝ) ≤
      1 + ∑ k ∈ nb j, (l.countP (fun a => a.2 && decide (a.1 = k)) : ℝ) := by
    exact_mod_cast h1
  refine h3.trans (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => (hfail k).trans ?_
  exact le_mul_of_one_le_right hC (by exact_mod_cast hw k)

end SigmaModel.HistorySupportedReconstruction
