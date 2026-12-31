module

public import SigmaModel.Proofs.Cal.Simulator.Attempt
public import SigmaModel.Proofs.Hist.RunLaw.Mass
public import SigmaModel.Proofs.Hist.Reconstruction.Words

/-!
# Deterministic traces of restricted seeded runs, P2:L4633–4635

A completed trace is unique. Its length stays within the history budget because
every returned failure is supported and restriction only shrinks the pending sets.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalSimulator

open Compact Hist HistorySupportedReconstruction HistoryRestrictedRun

noncomputable section

variable {X Y J : Type} [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ}

def seedPriority (d : StepData X Y (Site R R) J n) (u : Cal.Seeds d) (j : J) : ℝ :=
  (u j).1.val

def pendingStep (d : StepData X Y (Site R R) J n) (S A : Finset J)
    (a : Attempt d.rules) : Finset J :=
  HistorySupportedReconstruction.step (fun j => neighbours d.rules j ∩ S) A (tag a)

def SeedTrace (d : StepData X Y (Site R R) J n) (C : ℝ) (S : Finset J) (u : Cal.Seeds d) :
    Finset J → (J → ℕ) → State X Y n → List (Attempt d.rules) → Prop
  | A, _, _, [] => A = ∅
  | A, c, r, a :: w =>
    HistoryRunLaw.Least (seedPriority d u) A a.1 ∧
    a.2 = (outcome d C a.1 r ((u a.1).2 (c a.1))).getRight? ∧
    SeedTrace d C S u (pendingStep d S A a)
      (Function.update c a.1 (c a.1 + 1)) (attemptMap a r) w

omit [NeZero R] in
theorem seedTrace_unique {S A : Finset J} {u : Cal.Seeds d} {c : J → ℕ} {r : State X Y n}
    {l l' : List (Attempt d.rules)} (h : SeedTrace d C S u A c r l)
    (h' : SeedTrace d C S u A c r l') : l = l' := by
  induction l generalizing A c r l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons b l' => exact (Finset.notMem_empty b.1 ((show A = ∅ from h) ▸ h'.1.1)).elim
  | cons a l ih =>
    cases l' with
    | nil => exact (Finset.notMem_empty a.1 ((show A = ∅ from h') ▸ h.1.1)).elim
    | cons b l' =>
      have hj := HistoryRunLaw.least_unique h.1 h'.1
      obtain ⟨j, x⟩ := a
      obtain ⟨k, y⟩ := b
      change j = k at hj
      subst k
      have hm : x = y := h.2.1.trans h'.2.1.symm
      subst y
      exact congrArg (List.cons _) (ih h.2.2 h'.2.2)

omit [NeZero R] in
theorem seedTrace_sched {S A : Finset J} {u : Cal.Seeds d} {c : J → ℕ} {r : State X Y n}
    {l : List (Attempt d.rules)} (h : SeedTrace d C S u A c r l) :
    Sched (fun j => neighbours d.rules j ∩ S) (seedPriority d u) A (l.map tag) := by
  induction l generalizing A c r with
  | nil => exact h
  | cons a l ih =>
    exact ⟨h.1.1, fun k hk => (key_le_iff _ _).mpr (h.1.2 k hk), ih h.2.2⟩

omit [NeZero R] in
theorem pendingStep_mono_full (S : Finset J) {A B : Finset J} (h : A ⊆ B)
    (a : Attempt d.rules) : pendingStep d S A a ⊆ HistoryRunLaw.step B a := by
  obtain ⟨j, _ | m⟩ := a
  · exact Finset.erase_subset_erase _ h
  · exact Finset.union_subset_union h Finset.inter_subset_left

omit [NeZero R] in
theorem fold_pending_subset_full (S : Finset J) {A B : Finset J} (h : A ⊆ B)
    (l : List (Attempt d.rules)) :
    l.foldl (pendingStep d S) A ⊆ l.foldl HistoryRunLaw.step B := by
  induction l generalizing A B with
  | nil => exact h
  | cons a l ih => exact ih (pendingStep_mono_full S h a)

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {P : ℕ} {c₀ cPath : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
theorem seedTrace_extend (hd : RuleProperties d C P c₀ cPath) {r : State X Y n}
    (hr : r ∈ d.inputSupport) (S : Finset J) (u : Cal.Seeds d)
    (k : ℕ) (w : List (Attempt d.rules))
    (hw : SupportedWord r w) (ha : HistoryRunLaw.Adm Finset.univ w)
    (hk : w.length + k = d.budget) (c : J → ℕ) :
    ∃ l : List (Attempt d.rules), l.length ≤ k ∧
      SeedTrace d C S u (w.foldl (pendingStep d S) S) c (runState r w) l := by
  induction k generalizing w c with
  | zero =>
    have hfull := HistoryRunLaw.attempts_le_budget hd hr w hw ha
    have hA : w.foldl HistoryRunLaw.step Finset.univ = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    refine ⟨[], le_rfl, ?_⟩
    change w.foldl (pendingStep d S) S = ∅
    exact Finset.subset_empty.mp (hA ▸ fold_pending_subset_full S (Finset.subset_univ S) w)
  | succ k ih =>
    let A := w.foldl (pendingStep d S) S
    rcases A.eq_empty_or_nonempty with hA | hA
    · exact ⟨[], Nat.zero_le _, hA⟩
    obtain ⟨j, hj⟩ := HistoryRunLaw.exists_least (seedPriority d u) hA
    let a : Attempt d.rules := ⟨j, (outcome d C j (runState r w) ((u j).2 (c j))).getRight?⟩
    have hsa : Supported a (runState r w) :=
      outcome_supported (zero_lt_one.trans_le hd.positive.1) _ _ _
    have hwa : HistoryRunLaw.Adm Finset.univ (w ++ [a]) :=
      (HistoryRunLaw.adm_append _ _ _).mpr
        ⟨ha, fold_pending_subset_full S (Finset.subset_univ S) w hj.1⟩
    have hk' : (w ++ [a]).length + k = d.budget := by simp; omega
    obtain ⟨l, hl, ht⟩ := ih (w ++ [a]) (HistoryRunLaw.supportedWord_snoc hw hsa) hwa hk'
      (Function.update c j (c j + 1))
    refine ⟨a :: l, Nat.succ_le_succ hl, hj, rfl, ?_⟩
    simpa only [runState, List.foldl_append, List.foldl_cons, List.foldl_nil] using ht

omit [DecidableEq X] [DecidableEq Y] in
theorem seedTrace_exists (hd : RuleProperties d C P c₀ cPath) {r : State X Y n}
    (hr : r ∈ d.inputSupport) (S : Finset J) (u : Cal.Seeds d) :
    ∃ l : List (Attempt d.rules), l.length ≤ d.budget ∧
      SeedTrace d C S u S (fun _ => 0) r l :=
  seedTrace_extend hd hr S u d.budget [] (fun i => i.elim0) True.intro (Nat.zero_add _) _

end
end SigmaModel.CalSimulator
