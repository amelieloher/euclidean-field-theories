module

public import SigmaModel.Proofs.Tilt.SharedLaw.Candidates

/-!
# Encoding the adaptive run for TiltSharedLaw (P2:L1781, L1823–1830, L5670)
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Tilt SigmaModel.HistoryRunLaw

namespace SigmaModel.TiltSharedLaw

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J]
  {n R : ℕ} [NeZero R] (d : StepData X Y (Site R R) J n)
  {Ω : J → Type} (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)

local notation "run" => sharedRun d out Finset.univ

omit [Fintype X] [Fintype Y] [NeZero R] in
private theorem shared_take (z : State X Y n × Seeds J Ω d.budget)
    (N k : ℕ) (hk : k ≤ (run z.2 z.1 N).length) :
    run z.2 z.1 k = (run z.2 z.1 N).take k := by
  induction N with
  | zero =>
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    rfl
  | succ N ih =>
    rw [sharedRun] at hk ⊢
    cases hj : nextLabel z.2.1 (pendingAfter d Finset.univ (run z.2 z.1 N)) with
    | none => simpa only [hj] using ih (by simpa only [hj] using hk)
    | some j =>
      simp only [hj] at hk ⊢
      have hN := (shared_length_or_stopped d out Finset.univ z.2 z.1 N).resolve_right
        (by rw [hj]; exact Option.some_ne_none _)
      by_cases h : k ≤ (run z.2 z.1 N).length
      · rw [List.take_append_of_le_length h]
        exact ih h
      · have h' : k = N+1 := by
          simp only [List.length_append, List.length_singleton, hN] at hk
          omega
        subst k
        rw [sharedRun, hj]
        exact (List.take_of_length_le (by simp only [List.length_append, List.length_singleton,
          hN, le_refl])).symm

omit [Fintype X] [Fintype Y] [NeZero R] in
private theorem shared_attempt (z : State X Y n × Seeds J Ω d.budget)
    (N k : ℕ) (hk : k < (run z.2 z.1 N).length) :
    let w := run z.2 z.1 N
    let a := getElem w k hk
    nextLabel z.2.1 (pendingAfter d Finset.univ (w.take k)) = some a.1 ∧
    a.2 = (out a.1 (runState z.1 (w.take k),
      z.2.2 a.1 (Fin.ofNat _ (attemptsOf d (w.take k) a.1)))).getRight? := by
  have h := shared_take d out z N (k+1) hk
  rw [sharedRun, shared_take d out z N k (Nat.le_of_lt hk),
    List.take_succ_eq_append_getElem hk] at h
  dsimp only
  cases hnext : nextLabel z.2.1 (pendingAfter d Finset.univ ((run z.2 z.1 N).take k)) with
  | none =>
    rw [hnext] at h
    have he := congrArg List.length h
    simp at he
    omega
  | some j =>
    rw [hnext] at h
    have ha := List.singleton_inj.mp (List.append_cancel_left h)
    generalize getElem (run z.2 z.1 N) k hk = a at ha ⊢
    rw [← ha]
    exact ⟨rfl, rfl⟩

private def sumOfOption {A : Type*} : Option A → Unit ⊕ A
  | none => Sum.inl ()
  | some a => Sum.inr a

private theorem getRight_sumOfOption {A : Type*} (a : Option A) :
    (sumOfOption a).getRight? = a := by cases a <;> rfl

/-- Encode a bounded list of attempts as a full-label word. -/
private def encode (p : J → ℝ) (w : List (Attempt d.rules)) (hw : w.length ≤ d.budget) : d.Word :=
  ⟨(Finset.univ, ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, fun i =>
      let a := getElem w i.val i.isLt
      (a.1, a.2.isSome)⟩),
    (fun j => p j, fun i => sumOfOption (getElem w i.val i.isLt).2)⟩

omit [Fintype X] [Fintype Y] [NeZero R] in
omit [LinearOrder J] in
private theorem encode_attempt (p : J → ℝ) (w : List (Attempt d.rules))
    (hw : w.length ≤ d.budget) (i : Fin w.length) :
    (encode d p w hw).attempt i = getElem w i.val i.isLt := by
  simp only [encode, Hist.Word.attempt, getRight_sumOfOption]

omit [Fintype X] [Fintype Y] [LinearOrder J] [NeZero R] in
private theorem encode_attempts (p : J → ℝ) (w : List (Attempt d.rules))
    (hw : w.length ≤ d.budget) : (encode d p w hw).attempts = w := by
  change List.ofFn (fun i : Fin w.length => (encode d p w hw).attempt i) = w
  exact (congrArg List.ofFn (funext (encode_attempt d p w hw))).trans List.ofFn_getElem

private theorem sumRight_injective {A : Type*} :
    Function.Injective (Sum.getRight? : Unit ⊕ A → Option A) := by
  rintro (_ | a) (_ | b) h <;> simp_all

omit [Fintype X] [Fintype Y] [NeZero R] in
private theorem encode_eq_candidate (z : State X Y n × Seeds J Ω d.budget) :
    let w := run z.2 z.1 d.budget
    let g := encode d z.2.1 w (shared_length_le d out Finset.univ z.2 z.1 _)
    candidate d out g.1 z = g := by
  dsimp only
  let w := run z.2 z.1 d.budget
  let g := encode d z.2.1 w (shared_length_le d out Finset.univ z.2 z.1 _)
  let s : Fin w.length → J := fun i => (g.1.2.2 i).1
  change (⟨g.1, (_, replay d out s z.1 (readSchedule s z.2.2))⟩ : d.Word) = g
  have hg : g.attempts = w := encode_attempts d _ _ _
  have he : replay d out s z.1 (readSchedule s z.2.2) = g.2.2 := by
    apply replay_unique
    intro i
    have hlist : scheduledAttempts d s g.2.2 = w := hg
    have hoc := scheduled_attemptsOf d s g.2.2 i
    change g.2.2 i = out (s i)
      (runState z.1 ((scheduledAttempts d s g.2.2).take i.val),
        z.2.2 (s i) (Fin.ofNat _ (occurrence s i)))
    rw [← hoc, hlist]
    have h : (getElem w i.val i.isLt).2 = (out (s i) (runState z.1 (w.take i.val),
        z.2.2 (s i) (Fin.ofNat _ (attemptsOf d (w.take i.val) (s i))))).getRight? :=
      (shared_attempt d out z d.budget i.val i.isLt).2
    have henc : (g.2.2 i).getRight? = (getElem w i.val i.isLt).2 :=
      getRight_sumOfOption _
    apply sumRight_injective
    exact henc.trans h
  rw [he]
  rfl

theorem exists_full_candidate {C c₀ cPath : ℝ} {P : ℕ} (hd : RuleProperties d C P c₀ cPath)
    (hs : ∀ j r w mark, out j (r,w) = Sum.inr mark → 0 < (d.rules j).fail (r,mark))
    (z : State X Y n × Seeds J Ω d.budget) (hr : z.1 ∈ d.inputSupport)
    (hp : ∀ j, z.2.1 j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s, candidate d out s z ∈ fullWords d := by
  let w := run z.2 z.1 d.budget
  let g := encode d z.2.1 w (shared_length_le d out Finset.univ z.2 z.1 _)
  have hg : g.attempts = w := encode_attempts d _ _ _
  have hpr : g.priority = z.2.1 := funext fun j => dite_eq_left (Finset.mem_univ j)
  have hu : g.1.1 = Finset.univ := rfl
  refine ⟨g.1, ?_⟩
  rw [encode_eq_candidate d out z]
  refine ⟨(valid_iff_ordered g hu).mpr ⟨fun j => hpr.symm ▸ hp j, ?_, ?_⟩, hu⟩
  · intro i
    exact congrArg (fun a : Attempt d.rules => a.2.isSome) (encode_attempt d _ _ _ i)
  · rw [hpr, show g.attempts = List.ofFn g.attempt from rfl, ordered_ofFn]
    change (∀ i, Least z.2.1 ((g.attempts.take i.val).foldl HistoryRunLaw.step Finset.univ)
      (g.attempt i).1) ∧ g.attempts.foldl HistoryRunLaw.step Finset.univ = ∅
    rw [hg, ← pendingAfter_univ d]
    refine ⟨fun i => ?_, nextLabel_eq_none.mp (shared_terminated d hd hr out hs z.2)⟩
    rw [← pendingAfter_univ d, encode_attempt d _ _ _ i]
    exact nextLabel_eq_some.mp (shared_attempt d out z d.budget i.val i.isLt).1

end

end SigmaModel.TiltSharedLaw
