module

public import SigmaModel.Defs.Tilt.Shared
public import SigmaModel.Proofs.Hist.RunLaw.Mass

/-!
# Termination for TiltSharedLaw
The least-pending rule and the attempt budget (P2:L1781, L1823–1833, L5675).
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Tilt SigmaModel.HistoryRunLaw

namespace SigmaModel.TiltSharedLaw

noncomputable section

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ}

theorem nextLabel_eq_some {p : J → ℝ} {A : Finset J} {j : J} :
    nextLabel p A = some j ↔ Least p A j := by
  classical
  unfold nextLabel
  split_ifs with h
  · constructor
    · rintro e
      exact (Option.some.inj e) ▸ h.choose_spec
    · intro hj
      exact congrArg some (least_unique h.choose_spec hj)
  · exact ⟨fun e => e.elim, fun hj => False.elim (h ⟨j, hj⟩)⟩

theorem nextLabel_eq_none {p : J → ℝ} {A : Finset J} :
    nextLabel p A = none ↔ A = ∅ := by
  constructor
  · intro h
    by_contra hA
    obtain ⟨j, hj⟩ := exists_least p (Finset.nonempty_iff_ne_empty.mpr hA)
    rw [nextLabel_eq_some.mpr hj] at h
    contradiction
  · rintro rfl
    cases h : nextLabel p (∅ : Finset J) with
    | none => rfl
    | some j => exact False.elim (Finset.notMem_empty _ (nextLabel_eq_some.mp h).1)

variable (d : StepData X Y B J n) {Ω : J → Type}
  (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem pendingAfter_univ (l : List (Attempt d.rules)) :
    pendingAfter d Finset.univ l = l.foldl HistoryRunLaw.step Finset.univ := by
  unfold pendingAfter
  congr 1
  funext A a
  obtain ⟨j, _ | mark⟩ := a
  · rfl
  · simp only [HistoryRunLaw.step, Finset.inter_univ]

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem shared_length_le (S : Finset J) (ω : Seeds J Ω d.budget) (r : State X Y n) (k : ℕ) :
    (sharedRun d out S ω r k).length ≤ k := by
  induction k with
  | zero => simp [sharedRun]
  | succ k ih =>
    rw [sharedRun]
    split
    · omega
    · simp only [List.length_append, List.length_singleton]
      omega

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem shared_admissible_supported
    (hs : ∀ j r w mark, out j (r,w) = Sum.inr mark → 0 < (d.rules j).fail (r,mark))
    (ω : Seeds J Ω d.budget) (r : State X Y n) (k : ℕ) :
    Adm Finset.univ (sharedRun d out Finset.univ ω r k) ∧
      SupportedWord r (sharedRun d out Finset.univ ω r k) := by
  induction k with
  | zero => exact ⟨trivial, fun i => i.elim0⟩
  | succ k ih =>
    rw [sharedRun]
    split
    · exact ih
    · rename_i j hj
      refine ⟨(adm_append _ _ _).2 ⟨ih.1, ?_⟩, supportedWord_snoc ih.2 ?_⟩
      · rw [← pendingAfter_univ d]
        exact (nextLabel_eq_some.mp hj).1
      · generalize he : out j _ = v
        cases v with
        | inl u => trivial
        | inr mark => exact subset_closure (hs _ _ _ _ he)

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem shared_stopped (S : Finset J) (ω : Seeds J Ω d.budget) (r : State X Y n)
    {k : ℕ} (hk : nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r k)) = none) :
    ∀ t : ℕ, sharedRun d out S ω r (k + t) = sharedRun d out S ω r k := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show k + (t + 1) = (k + t) + 1 from Nat.add_succ .., sharedRun]
    simp only [ih, hk]

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem shared_length_or_stopped (S : Finset J) (ω : Seeds J Ω d.budget)
    (r : State X Y n) (k : ℕ) :
    (sharedRun d out S ω r k).length = k ∨
      nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r k)) = none := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [sharedRun]
    split
    · exact Or.inr ‹_ = none›
    · rename_i j hj
      have h := ih.resolve_right (fun h => by rw [hj] at h; contradiction)
      exact Or.inl (by simp only [List.length_append, List.length_singleton, h])

theorem shared_terminated {R : ℕ} [NeZero R]
    (d : StepData X Y (Site R R) J n) {C c₀ cPath : ℝ} {P : ℕ}
    (hd : RuleProperties d C P c₀ cPath) {r : State X Y n} (hr : r ∈ d.inputSupport)
    (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)
    (hs : ∀ j r w mark, out j (r,w) = Sum.inr mark → 0 < (d.rules j).fail (r,mark))
    (ω : Seeds J Ω d.budget) :
    nextLabel ω.1 (pendingAfter d Finset.univ (sharedRun d out Finset.univ ω r d.budget)) =
      none := by
  rcases shared_length_or_stopped d out Finset.univ ω r d.budget with hlen | h
  · obtain ⟨ha, hw⟩ := shared_admissible_supported d out hs ω r d.budget
    have h := attempts_le_budget hd hr _ hw ha
    rw [hlen, ← pendingAfter_univ d] at h
    exact nextLabel_eq_none.mpr (Finset.card_eq_zero.mp (by omega))
  · exact h

end

end SigmaModel.TiltSharedLaw

