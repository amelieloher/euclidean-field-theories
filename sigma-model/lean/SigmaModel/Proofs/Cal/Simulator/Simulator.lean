module

public import SigmaModel.Proofs.Cal.Simulator.Trace

/-!
# The restricted simulator and its generated words, P2:L4633–4635

Complete traces are read from the shared seeds. An empty word is assigned where
no complete trace fits the word type. Every positive-weight input has a trace.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalSimulator

open Compact Hist HistorySupportedReconstruction

noncomputable section

variable {X Y J : Type} [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ}

def earlier {α : Type*} (label : α → J) (l : List α) (j : J) : ℕ :=
  (l.filter fun a => label a = j).length

omit [Fintype J] in
theorem earlier_cons {α : Type*} (label : α → J) (a : α) (l : List α) (j : J) :
    earlier label (a :: l) j = (if label a = j then 1 else 0) + earlier label l j := by
  by_cases h : label a = j <;> simp [earlier, h, Nat.add_comm]

omit [Fintype J] in
theorem update_add_earlier {α : Type*} (label : α → J) (c : J → ℕ) (a : α)
    (l : List α) (j : J) :
    Function.update c (label a) (c (label a) + 1) j + earlier label l j =
      c j + earlier label (a :: l) j := by
  rw [earlier_cons]
  by_cases h : label a = j
  · subst j
    simp [Nat.add_assoc]
  · simp [h, Ne.symm h]

def ReadsSeeds (d : StepData X Y (Site R R) J n) (C : ℝ)
    (u : Cal.Seeds d) (c : J → ℕ) (r : State X Y n) (l : List (Attempt d.rules)) : Prop :=
  ∀ i (hi : i < l.length),
    let a := getElem l i hi
    a.2 = (outcome d C a.1 (runState r (l.take i))
      ((u a.1).2 (c a.1 + earlier Sigma.fst (l.take i) a.1))).getRight?

omit [Fintype J] [NeZero R] in
theorem readsSeeds_cons {u : Cal.Seeds d} {c : J → ℕ} {r : State X Y n}
    {a : Attempt d.rules} {l : List (Attempt d.rules)} :
    ReadsSeeds d C u c r (a :: l) ↔
      a.2 = (outcome d C a.1 r ((u a.1).2 (c a.1))).getRight? ∧
      ReadsSeeds d C u (Function.update c a.1 (c a.1 + 1)) (attemptMap a r) l := by
  have hzero (h : 0 < (a :: l).length) :
      let b := getElem (a :: l) 0 h
      b.2 = (outcome d C b.1 (runState r ((a :: l).take 0))
        ((u b.1).2 (c b.1 + earlier Sigma.fst ((a :: l).take 0) b.1))).getRight? ↔
        a.2 = (outcome d C a.1 r ((u a.1).2 (c a.1))).getRight? := by
    simp [earlier, runState]
  have hsucc (i : ℕ) (hi : i + 1 < (a :: l).length) :
      let b := getElem (a :: l) (i+1) hi
      b.2 = (outcome d C b.1 (runState r ((a :: l).take (i+1)))
        ((u b.1).2 (c b.1 + earlier Sigma.fst ((a :: l).take (i+1)) b.1))).getRight? ↔
      let b := getElem l i (Nat.lt_of_succ_lt_succ hi)
      b.2 = (outcome d C b.1 (runState (attemptMap a r) (l.take i))
        ((u b.1).2 (Function.update c a.1 (c a.1 + 1) b.1 +
          earlier Sigma.fst (l.take i) b.1))).getRight? := by
    simp only [List.getElem_cons_succ, List.take_succ_cons, runState, List.foldl_cons]
    rw [update_add_earlier (label := fun a : Attempt d.rules => a.1)]
  constructor
  · intro h
    exact ⟨(hzero (by simp)).mp (h 0 (by simp)), fun i hi =>
      (hsucc i (Nat.succ_lt_succ hi)).mp (h (i + 1) (Nat.succ_lt_succ hi))⟩
  · rintro ⟨h, ht⟩ (i | i) hi
    · exact (hzero hi).mpr h
    · exact (hsucc i hi).mpr (ht i (Nat.lt_of_succ_lt_succ hi))

omit [NeZero R] in
theorem seedTrace_iff {S A : Finset J} {u : Cal.Seeds d} {c : J → ℕ} {r : State X Y n}
    {l : List (Attempt d.rules)} :
    SeedTrace d C S u A c r l ↔
      Sched (fun j => neighbours d.rules j ∩ S) (seedPriority d u) A (l.map tag) ∧
      ReadsSeeds d C u c r l := by
  induction l generalizing A c r with
  | nil => simp [SeedTrace, Sched, ReadsSeeds]
  | cons a l ih =>
    rw [readsSeeds_cons]
    simp only [SeedTrace, List.map_cons, Sched, HistoryRunLaw.Least, key_le_iff, tag]
    rw [ih]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ => ⟨⟨h₁, h₂, h₄⟩, h₃, h₅⟩,
      fun ⟨⟨h₁, h₂, h₄⟩, h₃, h₅⟩ => ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩⟩

def HasTrace (d : StepData X Y (Site R R) J n) (C : ℝ) (S : Finset J)
    (z : State X Y n × Cal.Seeds d) : Prop :=
  ∃ l : List (Attempt d.rules), l.length ≤ d.budget ∧
    SeedTrace d C S z.2 S (fun _ => 0) z.1 l

open Classical in
def simulator (d : StepData X Y (Site R R) J n) (C : ℝ) : Cal.Simulator d :=
  fun S z => if h : HasTrace d C S z then
    wordOf S (seedPriority d z.2) h.choose h.choose_spec.1
  else wordOf ∅ (fun _ => 0) [] (Nat.zero_le _)

omit [NeZero R] in
theorem simulator_of_trace {S : Finset J} {z : State X Y n × Cal.Seeds d}
    {l : List (Attempt d.rules)} (hl : l.length ≤ d.budget)
    (ht : SeedTrace d C S z.2 S (fun _ => 0) z.1 l) :
    simulator d C S z = wordOf S (seedPriority d z.2) l hl := by
  classical
  unfold simulator
  rw [dite_eq_left (show HasTrace d C S z from ⟨l, hl, ht⟩)]
  congr 1
  exact seedTrace_unique (Exists.choose_spec (show HasTrace d C S z from ⟨l, hl, ht⟩)).2 ht

omit [NeZero R] in
theorem valid_wordOf_trace {S : Finset J} {z : State X Y n × Cal.Seeds d}
    {l : List (Attempt d.rules)} (hl : l.length ≤ d.budget)
    (ht : SeedTrace d C S z.2 S (fun _ => 0) z.1 l) :
    (wordOf (budget := d.budget) S (seedPriority d z.2) l hl).Valid := by
  rw [valid_iff]
  refine ⟨fun j hj => ?_, flags_wordOf S (seedPriority d z.2) l hl, ?_⟩
  · change j ∈ S at hj
    rw [priority_wordOf _ _ _ hj]
    exact (z.2 j).1.property
  · rw [attempts_wordOf]
    exact sched_congr_p (fun _ hj => (priority_wordOf (seedPriority d z.2) l hl hj).symm)
      Finset.Subset.rfl (fun _ _ _ => Finset.inter_subset_right) (seedTrace_sched ht)

omit [Fintype J] [NeZero R] in
theorem readsSeeds_word {z : State X Y n × Cal.Seeds d} {g : d.Word}
    (h : ReadsSeeds d C z.2 (fun _ => 0) z.1 g.attempts)
    (i : Fin g.1.2.1.val) :
    (g.attempt i).2 = (outcome d C (g.attempt i).1
      (runState z.1 (g.attempts.take i.val))
      ((z.2 (g.attempt i).1).2 ((d.index g i).2 - 1))).getRight? := by
  have he : getElem g.attempts i.val (by rw [length_attempts]; exact i.isLt) =
      g.attempt i := by simp [Hist.Word.attempts]
  have hh := h i.val (by rw [length_attempts]; exact i.isLt)
  dsimp only at hh
  rw [he] at hh
  simpa only [zero_add, StepData.index, Nat.add_sub_cancel, earlier] using hh

omit [NeZero R] in
theorem trace_agree {S A : Finset J} (hl : ∀ j, (d.rules j).Local)
    {u u' : Cal.Seeds d} (hu : ∀ j ∈ S, u j = u' j) {c : J → ℕ}
    {r r' : State X Y n} (hr : d.Agree (S.biUnion fun j => (d.rules j).patch) r r')
    (hA : A ⊆ S) {l : List (Attempt d.rules)} (h : SeedTrace d C S u A c r l) :
    SeedTrace d C S u' A c r' l := by
  induction l generalizing A c r r' with
  | nil => exact h
  | cons a l ih =>
    have hj := hA h.1.1
    have hleast : HistoryRunLaw.Least (seedPriority d u') A a.1 :=
      ⟨h.1.1, fun k hk => by
        simpa only [seedPriority, ← hu _ hj, ← hu _ (hA hk)] using h.1.2 k hk⟩
    have hsub : (d.rules a.1).patch ⊆ S.biUnion fun j => (d.rules j).patch :=
      fun _ hb => Finset.mem_biUnion.mpr ⟨a.1, hj, hb⟩
    have hdraw := outcome_agree (C := C) hl a.1 (fun b hb => hr b (hsub hb))
      ((u a.1).2 (c a.1))
    refine ⟨hleast, ?_, ih ?_ (step_subset hA (fun _ => Finset.inter_subset_right)) h.2.2⟩
    · rw [← hu _ hj, ← hdraw]
      exact h.2.1
    · obtain ⟨j, _ | mark⟩ := a
      · exact hr
      · have he : AgreeOn d.block d.obsBlock (S.biUnion fun j => (d.rules j).patch) r r' :=
          ⟨fun x hx => hr (.inl x) hx, fun y hy => hr (.inr y) hy⟩
        have hm := map_agree (hl j) mark hsub he
        intro b hb
        cases b with
        | inl x => exact hm.1 x hb
        | inr y => exact hm.2 y hb

omit [NeZero R] in
theorem simulator_local (hl : ∀ j, (d.rules j).Local) (S : Finset J)
    {r r' : State X Y n} {u u' : Cal.Seeds d}
    (hr : d.Agree (S.biUnion fun j => (d.rules j).patch) r r')
    (hu : ∀ j ∈ S, u j = u' j) : simulator d C S (r,u) = simulator d C S (r',u') := by
  classical
  by_cases h : HasTrace d C S (r,u)
  · obtain ⟨l, hlen, ht⟩ := h
    have ht' := trace_agree hl hu hr Finset.Subset.rfl ht
    rw [simulator_of_trace hlen ht, simulator_of_trace hlen ht']
    refine word_ext rfl ((attempts_wordOf ..).trans (attempts_wordOf ..).symm)
      (flags_wordOf S (seedPriority d u) l hlen) (flags_wordOf S (seedPriority d u') l hlen)
      (fun j hj => ?_)
    change j ∈ S at hj
    rw [priority_wordOf _ _ _ hj, priority_wordOf _ _ _ hj]
    exact congrArg (fun w => w.1.val) (hu j hj)
  · have h' : ¬ HasTrace d C S (r',u') := fun ⟨l, hl', ht⟩ =>
      h ⟨l, hl', trace_agree hl (fun j hj => (hu j hj).symm)
        (fun b hb => (hr b hb).symm) Finset.Subset.rfl ht⟩
    simp only [simulator, dite_eq_right h, dite_eq_right h']

end
end SigmaModel.CalSimulator
