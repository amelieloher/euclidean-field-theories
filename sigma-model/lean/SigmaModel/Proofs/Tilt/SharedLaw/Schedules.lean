module

public import SigmaModel.Proofs.Tilt.SharedLaw.Termination

/-!
# Fixed schedules for TiltSharedLaw
Replay the outcomes at prescribed labels using one seed per occurrence (P2:L1823–1830, L5670).
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Tilt SigmaModel.HistoryRunLaw

namespace SigmaModel.TiltSharedLaw

noncomputable section

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ}
  (d : StepData X Y B J n) {Ω : J → Type}
  (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)

/-- The attempts described by a fixed label sequence and an array of outcomes. -/
def scheduledAttempts {m : ℕ} (s : Fin m → J)
    (u : ∀ i, Unit ⊕ (d.rules (s i)).Mark) : List (Attempt d.rules) :=
  List.ofFn fun i => ⟨s i, (u i).getRight?⟩

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] [LinearOrder J] in
theorem scheduledAttempts_succ {m : ℕ} (s : Fin (m+1) → J)
    (u : ∀ i, Unit ⊕ (d.rules (s i)).Mark) :
    scheduledAttempts d s u =
      ⟨s 0, (u 0).getRight?⟩ :: scheduledAttempts d (fun i => s i.succ) (fun i => u i.succ) := by
  exact List.ofFn_succ

/-- Draw outcomes successively along a prescribed schedule. -/
def replay : {m : ℕ} → (s : Fin m → J) → State X Y n → (∀ i, Ω (s i)) →
    (∀ i, Unit ⊕ (d.rules (s i)).Mark)
  | 0, _, _, _ => fun i => i.elim0
  | m + 1, s, r, w =>
    let u := out (s 0) (r, w 0)
    Fin.cons u (replay (fun i : Fin m => s i.succ) (attemptMap ⟨s 0, u.getRight?⟩ r)
      (fun i => w i.succ))

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] [LinearOrder J] in
theorem replay_apply {m : ℕ} (s : Fin m → J) (r : State X Y n) (w : ∀ i, Ω (s i))
    (i : Fin m) :
    replay d out s r w i =
      out (s i) (runState r ((scheduledAttempts d s (replay d out s r w)).take i.val), w i) := by
  induction m generalizing r with
  | zero => exact i.elim0
  | succ m ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [replay, Fin.cons_succ, scheduledAttempts_succ, Fin.val_succ, List.take_succ_cons]
      exact ih _ _ _ i

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] [LinearOrder J] in
theorem replay_unique {m : ℕ} (s : Fin m → J) (r : State X Y n) (w : ∀ i, Ω (s i))
    (u : ∀ i, Unit ⊕ (d.rules (s i)).Mark)
    (hu : ∀ i, u i = out (s i) (runState r ((scheduledAttempts d s u).take i.val), w i)) :
    replay d out s r w = u := by
  induction m generalizing r with
  | zero => exact funext fun i => i.elim0
  | succ m ih =>
    have h₀ : u 0 = out (s 0) (r, w 0) := hu 0
    have ht := ih (fun i => s i.succ) (attemptMap ⟨s 0, (u 0).getRight?⟩ r)
      (fun i => w i.succ) (fun i => u i.succ) (fun i => by
        simpa only [scheduledAttempts_succ d s u, Fin.val_succ, List.take_succ_cons,
          runState, List.foldl_cons] using
          hu i.succ)
    funext i
    cases i using Fin.cases with
    | zero => exact h₀.symm
    | succ i =>
      rw [replay, Fin.cons_succ, ← h₀, ht]

variable [∀ j, MeasurableSpace (Ω j)]

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] [LinearOrder J] in
theorem measurable_advance (hn : ∀ j, (d.rules j).Normalized) (j : J) :
    Measurable fun q : (Unit ⊕ (d.rules j).Mark) × State X Y n =>
      attemptMap (⟨j,q.1.getRight?⟩ : Attempt d.rules) q.2 := by
  apply measurable_sum_prod
  · exact measurable_snd
  · exact measurable_map_mark hn j

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] [LinearOrder J] in
theorem measurable_replay (hn : ∀ j, (d.rules j).Normalized)
    (ho : ∀ j, Measurable (out j)) {m : ℕ} (s : Fin m → J) :
    Measurable fun z : State X Y n × (∀ i, Ω (s i)) => replay d out s z.1 z.2 := by
  induction m with
  | zero => exact Measurable.of_eval fun i => i.elim0
  | succ m ih =>
    have hf : Measurable fun z : State X Y n × (∀ i, Ω (s i)) => out (s 0) (z.1,z.2 0) :=
      (ho _).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
    have hr := (measurable_advance d hn (s 0)).comp (hf.prodMk measurable_fst)
    have ht : Measurable fun z : State X Y n × (∀ i, Ω (s i)) => fun i : Fin m => z.2 i.succ :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_snd
    refine Measurable.of_eval fun i => ?_
    cases i using Fin.cases with
    | zero => exact hf
    | succ i =>
      exact (measurable_pi_apply i).comp ((ih fun q => s q.succ).comp (hr.prodMk ht))

end

end SigmaModel.TiltSharedLaw
