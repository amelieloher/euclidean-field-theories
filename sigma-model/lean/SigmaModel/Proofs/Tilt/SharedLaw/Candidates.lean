module

public import SigmaModel.Proofs.Tilt.SharedLaw.Coordinates
public import SigmaModel.Proofs.Tilt.SharedLaw.Schedules

/-!
# Candidate words for TiltSharedLaw
A prescribed shape represents the adaptive run exactly when it gives a valid full word
(P2:L1781, L1823–1830, L5670).
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Tilt SigmaModel.HistoryRunLaw

namespace SigmaModel.TiltSharedLaw

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J]
  {n R : ℕ} [NeZero R] (d : StepData X Y (Site R R) J n)
  {Ω : J → Type} (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)

/-- Replay one fixed shape, recording its priorities and its resulting outcomes. -/
def candidate (s : Shape J d.budget) (z : State X Y n × Seeds J Ω d.budget) : d.Word :=
  ⟨s, (fun j => z.2.1 j,
    replay d out (fun i => (s.2.2 i).1) z.1 (readSchedule (fun i => (s.2.2 i).1) z.2.2))⟩

omit [Fintype X] [Fintype Y] [NeZero R] in
theorem candidate_priority (s : Shape J d.budget) (z : State X Y n × Seeds J Ω d.budget)
    (h : s.1 = Finset.univ) : (candidate d out s z).priority = z.2.1 := by
  funext j
  exact dite_eq_left (h ▸ Finset.mem_univ j)

omit [Fintype X] [Fintype Y] [Fintype J] [NeZero R] in
theorem scheduled_attemptsOf {m : ℕ} (s : Fin m → J)
    (u : ∀ i, Unit ⊕ (d.rules (s i)).Mark) (i : Fin m) :
    attemptsOf d ((scheduledAttempts d s u).take i.val) (s i) = occurrence s i := by
  have h : (scheduledAttempts d s u).map (fun a => a.1) = List.ofFn s := by
    simp [scheduledAttempts, List.map_ofFn, Function.comp_def]
  unfold attemptsOf occurrence
  rw [← h, ← List.map_take, List.filter_map, List.length_map]
  rfl

omit [Fintype X] [Fintype Y] [Fintype J] [NeZero R] in
theorem candidate_read (s : Shape J d.budget) (z : State X Y n × Seeds J Ω d.budget)
    (i : Fin s.2.1.val) :
    let j := (s.2.2 i).1
    let g := candidate d out s z
    g.2.2 i = out j (runState z.1 (g.attempts.take i.val),
      z.2.2 j (Fin.ofNat _ (attemptsOf d (g.attempts.take i.val) j))) := by
  dsimp only [candidate]
  rw [replay_apply]
  have h := scheduled_attemptsOf d (fun i => (s.2.2 i).1)
    (replay d out (fun i => (s.2.2 i).1) z.1
      (readSchedule (fun i => (s.2.2 i).1) z.2.2)) i
  change _ = out _ (_, z.2.2 _ (Fin.ofNat _ (attemptsOf d
    ((scheduledAttempts d _ _).take i.val) _)))
  rw [h]
  rfl

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem attempts_get (g : d.Word) (i : Fin g.1.2.1.val) :
    getElem g.attempts i.val (by simp [Hist.Word.attempts]) = g.attempt i := by
  simp [Hist.Word.attempts]

omit [Fintype X] [Fintype Y] [NeZero R] in
theorem candidate_prefix (s : Shape J d.budget) (z : State X Y n × Seeds J Ω d.budget)
    (hv : candidate d out s z ∈ fullWords d) {k : ℕ} (hk : k ≤ s.2.1.val) :
    sharedRun d out Finset.univ z.2 z.1 k = (candidate d out s z).attempts.take k := by
  let g := candidate d out s z
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin s.2.1.val := ⟨k, hk⟩
    have hi := (valid_iff_ordered g hv.2).mp hv.1
    have hl := ((ordered_ofFn _ _ _).mp hi.2.2).1 i
    rw [candidate_priority d out s z hv.2, ← pendingAfter_univ d] at hl
    have hnext := nextLabel_eq_some.mpr hl
    have hu := candidate_read d out s z i
    rw [sharedRun]
    have ih' := ih (Nat.le_of_lt hk)
    have hn' : nextLabel z.2.1
        (pendingAfter d Finset.univ ((candidate d out s z).attempts.take k)) =
        some (s.2.2 i).1 := hnext
    simp only [ih', hn']
    have hlen : g.attempts.length = s.2.1.val := List.length_ofFn
    have hki : k < g.attempts.length := hlen.symm ▸ hk
    change _ = g.attempts.take (k+1)
    rw [List.take_succ_eq_append_getElem hki]
    have hlast : getElem g.attempts k hki = g.attempt i := attempts_get d g i
    rw [hlast]
    exact congrArg (fun u => g.attempts.take k ++ [⟨(s.2.2 i).1, u.getRight?⟩]) hu.symm

omit [Fintype X] [Fintype Y] [NeZero R] in
theorem candidate_attempts (s : Shape J d.budget) (z : State X Y n × Seeds J Ω d.budget)
    (hv : candidate d out s z ∈ fullWords d) :
    (candidate d out s z).attempts = sharedRun d out Finset.univ z.2 z.1 d.budget := by
  let g := candidate d out s z
  have hpre := candidate_prefix d out s z hv (k := s.2.1.val) le_rfl
  have hlen : g.attempts.length = s.2.1.val := List.length_ofFn
  rw [← hlen, List.take_length] at hpre
  have hend : pendingAfter d Finset.univ g.attempts = ∅ := by
    rw [pendingAfter_univ d]
    exact ((ordered_ofFn _ _ _).mp ((valid_iff_ordered g hv.2).mp hv.1).2.2).2
  have hstop := shared_stopped d out Finset.univ z.2 z.1
    (k := s.2.1.val) (by rw [← hlen, hpre, hend]; exact nextLabel_eq_none.mpr rfl)
    (d.budget - s.2.1.val)
  rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ s.2.1.isLt), ← hlen, hpre, eq_comm] at hstop

omit [Fintype X] [Fintype Y] [Fintype J] [NeZero R] in
theorem measurable_candidate [∀ j, MeasurableSpace (Ω j)]
    (hn : ∀ j, (d.rules j).Normalized) (ho : ∀ j, Measurable (out j))
    (s : Shape J d.budget) : Measurable (candidate d out s) := by
  apply (MovesMixture.measurableEmbedding_sigmaMk s).measurable.comp
  apply Measurable.prodMk
  · exact Measurable.of_eval fun j =>
      (measurable_pi_apply j.val).comp (measurable_fst.comp measurable_snd)
  · refine (measurable_replay d out hn ho _).comp (measurable_fst.prodMk ?_)
    refine Measurable.of_eval fun i => ?_
    exact (measurable_pi_apply _).comp
      ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))

end

end SigmaModel.TiltSharedLaw
