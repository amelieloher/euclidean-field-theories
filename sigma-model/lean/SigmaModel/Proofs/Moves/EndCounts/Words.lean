module

public import SigmaModel.Statements.Moves.Assembly
public import SigmaModel.Proofs.Moves.Potential.Geometry

/-! # Words of marked attempts (P2:L1600–1604, L1688, L1762–1767)

Only the failures change the state. A count of the failures per centre bounds the
failures touching a block, and the retest charge then bounds the attempts per label.
These lemmas serve CompactInitialCounts and CompactTerminalCounts.
-/

public section

namespace SigmaModel.MoveEndCounts

open Compact MovePotential Bg.PathGeometry

section Words

variable {X Y B J : Type*} [DecidableEq B] {block : X → B} {obs : Y → B} {n : ℕ}
  {rules : J → MoveRule X Y B block obs n}

theorem runState_cons (r : Config X n × Config Y n) (a : Attempt rules)
    (w : List (Attempt rules)) : runState r (a :: w) = runState (attemptMap a r) w := by
  simp [runState]

theorem runState_append_singleton (r : Config X n × Config Y n) (w : List (Attempt rules))
    (a : Attempt rules) : runState r (w ++ [a]) = attemptMap a (runState r w) := by
  simp [runState]

theorem attemptMap_of_success {a : Attempt rules} (h : failureAt a = false)
    (r : Config X n × Config Y n) : attemptMap a r = r := by
  obtain ⟨j, m⟩ := a
  cases m with
  | none => rfl
  | some m => simp [failureAt] at h

theorem supportedWord_cons (r : Config X n × Config Y n) (a : Attempt rules)
    (w : List (Attempt rules)) :
    SupportedWord r (a :: w) ↔ Supported a r ∧ SupportedWord (attemptMap a r) w := by
  refine (Fin.forall_fin_succ (n := w.length)
    (P := fun k => Supported (getElem (a :: w) k.val k.isLt)
      (runState r ((a :: w).take k.val)))).trans ?_
  simp [runState, SupportedWord]

/-- Successes can be removed from a word without changing its end state. -/
theorem runState_filter (r : Config X n × Config Y n) (w : List (Attempt rules)) :
    runState r (w.filter failureAt) = runState r w := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    rcases h : failureAt a with _ | _
    · rw [List.filter_cons_of_neg (by simp [h]), runState_cons,
        attemptMap_of_success h, ih]
    · rw [List.filter_cons_of_pos h, runState_cons, runState_cons, ih]

theorem supportedWord_filter {r : Config X n × Config Y n} {w : List (Attempt rules)}
    (hw : SupportedWord r w) : SupportedWord r (w.filter failureAt) := by
  induction w generalizing r with
  | nil => simpa using hw
  | cons a w ih =>
    rw [supportedWord_cons] at hw
    rcases h : failureAt a with _ | _
    · rw [List.filter_cons_of_neg (by simp [h])]
      have h₂ := hw.2
      rw [attemptMap_of_success h] at h₂
      exact ih h₂
    · rw [List.filter_cons_of_pos h, supportedWord_cons]
      exact ⟨hw.1, ih hw.2⟩

/-- Every state of a word is a state of its word of failures. -/
theorem runState_take_eq (r : Config X n × Config Y n) (w : List (Attempt rules)) (m : ℕ) :
    runState r (w.take m) =
      runState r ((w.filter failureAt).take ((w.take m).filter failureAt).length) := by
  rw [← List.prefix_iff_eq_take.mp ((List.take_prefix m w).filter failureAt), runState_filter]

/-- An invariant of the supported failures holds at every state of a word of failures. -/
theorem invariant_take {r : Config X n × Config Y n} {f : List (Attempt rules)}
    (I : Config X n × Config Y n → Prop)
    (step : ∀ z, I z → ∀ a : Attempt rules, Supported a z → failureAt a = true →
      I (attemptMap a z))
    (hr : I r) (hw : SupportedWord r f) (hf : ∀ a ∈ f, failureAt a = true) :
    ∀ j ≤ f.length, I (runState r (f.take j)) := by
  intro j
  induction j with
  | zero => intro _; simpa [runState] using hr
  | succ j ih =>
    intro hj
    have hlt : j < f.length := hj
    rw [← List.take_append_getElem hlt, runState_append_singleton]
    exact step _ (ih hlt.le) _ (hw ⟨j, hlt⟩) (hf _ (List.getElem_mem hlt))

end Words

theorem length_filter_eq_card {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length =
      (Finset.univ.filter fun i : Fin l.length => p (getElem l i.val i.isLt) = true).card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change ((a :: l).filter p).length = (Finset.univ.filter fun i : Fin (l.length + 1) =>
      p (getElem (a :: l) i.val i.isLt) = true).card
    rw [Fin.card_filter_univ_succ, List.filter_cons]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    split <;> simp [ih]

/-- A count of failures per centre bounds the failures touching a block. P2:L1688. -/
theorem touches_bound {X Y J : Type*} {R n : ℕ} {block : X → Site R R} {obs : Y → Site R R}
    {rules : J → MoveRule X Y (Site R R) block obs n} (w : List (Attempt rules)) (k N : ℕ)
    (hk : ∀ j, (rules j).moving ⊆ ball (rules j).centre k)
    (y : Fin (w.filter failureAt).length → Site R R)
    (hy : ∀ i : Fin (w.filter failureAt).length,
      y i ∈ (rules (getElem (w.filter failureAt) i.val i.isLt).1).moving)
    (hN : ∀ x, (Finset.univ.filter fun i => y i = x).card ≤ N) (o : Site R R) :
    (w.filter (touches o)).length ≤ N * (2 * (4 * k) + 1) ^ 2 := by
  have he : w.filter (touches o) = (w.filter failureAt).filter (touches o) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    unfold touches
    cases failureAt a <;> simp
  rw [he, length_filter_eq_card]
  refine le_trans (Finset.card_le_mul_card_image_of_maps_to (f := y) (t := ball o (4 * k))
    ?_ N ?_) (Nat.mul_le_mul_left N (ball_card_bound o (4 * k)))
  · intro i hi
    have ho : o ∈ (rules (getElem (w.filter failureAt) i.val i.isLt).1).moving := by
      have h := (Finset.mem_filter.mp hi).2
      simp only [touches, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2
    have h₁ := ball_dist (hk _ (hy i))
    have h₂ := ball_dist (hk _ ho)
    rw [Bg.PathGeometry.dist_comm] at h₂
    exact mem_ball_of_dist ((dist_triangle _ _ _).trans ((Nat.add_le_add h₁ h₂).trans (by omega)))
  · intro x _
    refine le_trans (Finset.card_le_card ?_) (hN x)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2

/-- The attempts at a label, from the failures per block. P2:L1762–1767. -/
theorem retest_bound (charge : CompactRetestCount.Stmt) (degree : CompactMoveGraphDegree.Stmt)
    {J : Type} [Fintype J] [DecidableEq J] {n R : ℕ} [NeZero R] (hR : 3 ≤ R)
    (rules : J → MoveRule (Site R R) Empty (Site R R) id noObs n) (k D Λ N : ℕ)
    (hr : ∀ j, (rules j).moving.Nonempty ∧ (rules j).moving ⊆ ball (rules j).centre k ∧
      (rules j).patch ⊆ ball (rules j).centre D)
    (hΛ : ∀ x, (Finset.univ.filter fun j => x ∈ (rules j).moving).card ≤ Λ)
    (w : List (Attempt rules)) (hreset : resetCondition w)
    (hN : ∀ o, (w.filter (touches o)).length ≤ N) (j : J) :
    (w.filter fun a => decide (a.1 = j)).length ≤
      1 + (1 + Λ * (8 * D + 4 * k + 1) ^ 2) * (2 * k + 1) ^ 2 * N := by
  have hdeg := (degree (Site R R) Empty J R n hR id noObs rules k D Λ hr hΛ).2
  refine compactRetestAssembly charge (Site R R) Empty (Site R R) J id noObs n rules w N
    ((2 * k + 1) ^ 2) (1 + Λ * (8 * D + 4 * k + 1) ^ 2) (fun j => (hr j).1) hreset hN
    (fun j => (Finset.card_le_card (hr j).2.1).trans (ball_card_bound _ k)) (fun j => ?_) j
  refine le_trans (Finset.card_le_card (t := insert j (Finset.univ.filter fun j' =>
    (rules j').patch ∩ (rules j).patch ≠ ∅)) ?_) ?_
  · intro i hi
    rcases (Finset.mem_filter.mp hi).2 with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · exact (Finset.card_insert_le _ _).trans (by
      rw [Nat.add_comm]
      exact Nat.add_le_add_left (hdeg j) 1)

end SigmaModel.MoveEndCounts
