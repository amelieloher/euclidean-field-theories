module

public import SigmaModel.Defs.Hist.Deletion
public import SigmaModel.Proofs.Hist.Balance.Measurable

/-!
# Measurability of words of histories (for u.hist.balance, P2:L2054–2058)

The inverse word, the local weight and the set of histories are measurable on the
space of marked words (x.hist.history, P2:L1823–1837, L1931–1947).
-/

public section

open MeasureTheory

namespace SigmaModel.HistBalance

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

/-- The measurability of the ingredients of a step. -/
structure Regular : Prop where
  normalized : ∀ j, (d.rules j).Normalized
  jac : ∀ j, Measurable fun z : (d.rules j).Mark × State X Y n => d.invJac j z.1 z.2
  cutoff : ∀ z, Measurable (d.cutoff z)
  energy : Measurable d.energy

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- A property of the shape of a word is measurable. -/
theorem measurableSet_shape (p : Shape J d.budget → Prop) :
    MeasurableSet {g : d.Word | p g.1} :=
  MeasurableSpace.measurableSet_iInf.2 fun s =>
    show MeasurableSet {_q : (s.1 → ℝ) × Marks d.rules s | p s} from MeasurableSet.const _

variable {d}

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
private theorem measurable_back (hd : Regular d) (s : Shape J d.budget)
    (l : List (Fin s.2.1.val)) :
    Measurable fun p : Marks d.rules s × State X Y n =>
      l.foldl (fun z k => (attemptMap (rules := d.rules)
        ⟨(s.2.2 k).1, (p.1 k).getRight?⟩).symm z) p.2 := by
  refine measurable_foldl (fun k (p : Marks d.rules s × State X Y n) z =>
    (attemptMap (rules := d.rules) ⟨(s.2.2 k).1, (p.1 k).getRight?⟩).symm z) (fun k => ?_) l
    (f := Prod.snd) measurable_snd
  have h : Measurable fun q : (Unit ⊕ (d.rules (s.2.2 k).1).Mark) × State X Y n =>
      (attemptMap (rules := d.rules) ⟨(s.2.2 k).1, q.1.getRight?⟩).symm q.2 :=
    measurable_sum_prod measurable_snd (hd.normalized _).2.2.2.2.2.1
  have hm : Measurable fun p : (Marks d.rules s × State X Y n) × State X Y n =>
      (p.1.1 k, p.2) :=
    ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have := h.comp hm
  exact this

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem preTest_eq (s : Shape J d.budget) (q : (s.1 → ℝ) × Marks d.rules s)
    (r : State X Y n) (i : ℕ) :
    d.preTest ⟨s, q⟩ r i = (((List.finRange s.2.1.val).drop i).reverse).foldl
      (fun z k => (attemptMap (rules := d.rules)
        ⟨(s.2.2 k).1, (q.2 k).getRight?⟩).symm z) r := by
  simp only [StepData.preTest, Word.attempts, List.ofFn_eq_map, ← List.map_drop,
    ← List.map_reverse, List.foldl_map]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem undo_eq (s : Shape J d.budget) (q : (s.1 → ℝ) × Marks d.rules s)
    (r : State X Y n) :
    Word.undo (rules := d.rules) ⟨s, q⟩ r = ((List.finRange s.2.1.val).reverse).foldl
      (fun z k => (attemptMap (rules := d.rules)
        ⟨(s.2.2 k).1, (q.2 k).getRight?⟩).symm z) r := by
  simp only [Word.undo, Word.attempts, List.ofFn_eq_map, ← List.map_reverse, List.foldl_map]
  rfl

omit [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
theorem measurable_wordUndo (hd : Regular d) :
    Measurable fun p : d.Word × State X Y n => p.1.undo p.2 := by
  refine measurable_sigma_prod fun s => ?_
  simp only [undo_eq]
  exact (measurable_back hd s _).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
private theorem measurable_preTest (hd : Regular d) (s : Shape J d.budget) (r : State X Y n)
    (i : ℕ) :
    Measurable fun q : (s.1 → ℝ) × Marks d.rules s => d.preTest ⟨s, q⟩ r i := by
  simp only [preTest_eq]
  exact (measurable_back hd s _).comp (measurable_snd.prodMk measurable_const)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
private theorem measurable_jacobian (hd : Regular d) (s : Shape J d.budget)
    (r : State X Y n) :
    Measurable fun q : (s.1 → ℝ) × Marks d.rules s => d.jacobian ⟨s, q⟩ r := by
  have key : ∀ i : Fin s.2.1.val, Measurable fun q : (s.1 → ℝ) × Marks d.rules s =>
      Sum.elim (fun _ => (1 : ℝ))
        (fun m => d.invJac (s.2.2 i).1 m (d.preTest ⟨s, q⟩ r (i.val + 1))) (q.2 i) := by
    intro i
    have h : Measurable fun p : (Unit ⊕ (d.rules (s.2.2 i).1).Mark) × State X Y n =>
        Sum.elim (fun _ => (1 : ℝ)) (fun m => d.invJac (s.2.2 i).1 m p.2) p.1 :=
      measurable_sum_prod measurable_const (hd.jac _)
    exact h.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      (measurable_preTest hd s r (i.val + 1)))
  have e : (fun q : (s.1 → ℝ) × Marks d.rules s => d.jacobian ⟨s, q⟩ r) =
      fun q => ∏ i : Fin s.2.1.val, Sum.elim (fun _ => (1 : ℝ))
        (fun m => d.invJac (s.2.2 i).1 m (d.preTest ⟨s, q⟩ r (i.val + 1))) (q.2 i) := by
    funext q
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Word.attempt]
    cases q.2 i <;> rfl
  rw [e]
  exact Finset.measurable_prod Finset.univ fun i _ => key i

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
private theorem measurable_densities (hd : Regular d) (s : Shape J d.budget)
    (r : State X Y n) (i : Fin s.2.1.val) :
    Measurable fun q : (s.1 → ℝ) × Marks d.rules s => d.attemptDensity ⟨s, q⟩ r i := by
  have h : Measurable fun p : (Unit ⊕ (d.rules (s.2.2 i).1).Mark) × State X Y n =>
      Sum.elim (fun _ => (d.rules (s.2.2 i).1).pass p.2)
        (fun m => (d.rules (s.2.2 i).1).fail (p.2, m)) p.1 :=
    measurable_sum_prod ((hd.normalized _).2.2.1.comp measurable_snd)
      ((hd.normalized _).2.2.2.1.comp measurable_swap)
  have hc := h.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
    (measurable_preTest hd s r i.val))
  have e : (fun q : (s.1 → ℝ) × Marks d.rules s => d.attemptDensity ⟨s, q⟩ r i) =
      fun q => Sum.elim (fun _ => (d.rules (s.2.2 i).1).pass (d.preTest ⟨s, q⟩ r i.val))
        (fun m => (d.rules (s.2.2 i).1).fail (d.preTest ⟨s, q⟩ r i.val, m)) (q.2 i) := by
    funext q
    simp only [StepData.attemptDensity, Word.attempt]
    cases q.2 i <;> rfl
  rw [e]
  exact hc

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_localWeight (hd : Regular d) (r : State X Y n) :
    Measurable fun g : d.Word => d.localWeight g r := by
  classical
  refine measurable_sigma_domain fun s => ?_
  have h₂ : Measurable fun q : (s.1 → ℝ) × Marks d.rules s =>
      ∏ i : Fin s.2.1.val, if ∀ j : Fin s.2.1.val, i < j → (s.2.2 j).1 ≠ (s.2.2 i).1 then 1
        else d.attemptDensity ⟨s, q⟩ r i := by
    refine Finset.measurable_prod _ fun i _ => ?_
    split_ifs
    · exact measurable_const
    · exact measurable_densities hd s r i
  have h₃ : Measurable fun q : (s.1 → ℝ) × Marks d.rules s =>
      ∏ z ∈ Finset.univ.filter (fun z => (d.cutoffPatch z ∩
        s.failures.biUnion fun j => (d.rules j).moving).Nonempty),
        d.cutoff z (Word.undo (rules := d.rules) ⟨s, q⟩ r) := by
    refine Finset.measurable_prod _ fun z _ => (hd.cutoff z).comp ?_
    exact (measurable_wordUndo hd).comp
      (((measurableEmbedding_sigmaMk s).measurable).prodMk measurable_const)
  have e : (fun q : (s.1 → ℝ) × Marks d.rules s => d.localWeight ⟨s, q⟩ r) = fun q =>
      d.jacobian ⟨s, q⟩ r *
      (∏ i : Fin s.2.1.val, if ∀ j : Fin s.2.1.val, i < j → (s.2.2 j).1 ≠ (s.2.2 i).1 then 1
        else d.attemptDensity ⟨s, q⟩ r i) *
      ∏ z ∈ Finset.univ.filter (fun z => (d.cutoffPatch z ∩
        s.failures.biUnion fun j => (d.rules j).moving).Nonempty),
        d.cutoff z (Word.undo (rules := d.rules) ⟨s, q⟩ r) := by
    funext q
    unfold StepData.localWeight
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact ite_congr (by rfl) (fun _ => rfl) (fun _ => rfl)
  rw [e]
  exact ((measurable_jacobian hd s r).mul h₂).mul h₃

/-- The pending set of a fixed shape, read from the outcomes of the attempts. -/
private noncomputable def pendingOf (s : Shape J d.budget) (β : Fin s.2.1.val → Bool) (k : ℕ) :
    Finset J :=
  (((List.finRange s.2.1.val).map fun i => ((s.2.2 i).1, β i)).take k).foldl
    (fun A a => if a.2 then A ∪ (neighbours d.rules a.1 ∩ s.1) else A.erase a.1) s.1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem pending_eq (s : Shape J d.budget) (q : (s.1 → ℝ) × Marks d.rules s) (k : ℕ) :
    Word.pending (rules := d.rules) ⟨s, q⟩ k = pendingOf s (fun i => (q.2 i).isRight) k := by
  simp only [Word.pending, pendingOf, Word.attempts, List.ofFn_eq_map, ← List.map_take,
    List.foldl_map]
  refine congrFun (congrFun (congrArg List.foldl (funext fun A => funext fun i => ?_)) _) _
  simp only [Word.attempt]
  cases q.2 i <;> rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_valid :
    MeasurableSet {g : d.Word | g.Valid} := by
  classical
  refine MeasurableSpace.measurableSet_iInf.2 fun s => ?_
  change MeasurableSet {q : (s.1 → ℝ) × Marks d.rules s |
    Word.Valid (rules := d.rules) ⟨s, q⟩}
  have hprio : ∀ j, Measurable fun q : (s.1 → ℝ) × Marks d.rules s =>
      Word.priority (rules := d.rules) ⟨s, q⟩ j := by
    intro j
    unfold Word.priority
    by_cases hj : j ∈ s.1
    · simp only [hj, dite_true]
      exact (measurable_pi_apply (⟨j, hj⟩ : s.1)).comp measurable_fst
    · simp only [hj, dite_false]
      exact measurable_const
  have hout : Measurable fun q : (s.1 → ℝ) × Marks d.rules s => fun i => (q.2 i).isRight := by
    refine measurable_pi_iff.2 fun i => ?_
    have h : Measurable (Sum.isRight : Unit ⊕ (d.rules (s.2.2 i).1).Mark → Bool) := by
      have e : (Sum.isRight : Unit ⊕ (d.rules (s.2.2 i).1).Mark → Bool) =
          Sum.elim (fun _ => false) (fun _ => true) := by
        funext x
        cases x <;> rfl
      rw [e]
      exact measurable_const.sumElim measurable_const
    exact h.comp ((measurable_pi_apply i).comp measurable_snd)
  have e : {q : (s.1 → ℝ) × Marks d.rules s | Word.Valid (rules := d.rules) ⟨s, q⟩} =
      {q | ∀ j ∈ s.1, 0 ≤ Word.priority (rules := d.rules) ⟨s, q⟩ j ∧
        Word.priority (rules := d.rules) ⟨s, q⟩ j ≤ 1} ∩
      ⋃ β : Fin s.2.1.val → Bool, {q | (fun i => (q.2 i).isRight) = β} ∩
        ((⋂ i : Fin s.2.1.val, {q | (s.2.2 i).1 ∈ pendingOf s β i.val ∧
          β i = (s.2.2 i).2 ∧ ∀ k ∈ pendingOf s β i.val,
            Word.priority (rules := d.rules) ⟨s, q⟩ (s.2.2 i).1 <
              Word.priority (rules := d.rules) ⟨s, q⟩ k ∨
            (Word.priority (rules := d.rules) ⟨s, q⟩ (s.2.2 i).1 =
              Word.priority (rules := d.rules) ⟨s, q⟩ k ∧ (s.2.2 i).1 ≤ k)}) ∩
          {_q | pendingOf s β s.2.1.val = ∅}) := by
    ext q
    have hsome : ∀ i, (Word.attempt (rules := d.rules) ⟨s, q⟩ i).2.isSome = (q.2 i).isRight := by
      intro i
      simp only [Word.attempt]
      cases q.2 i <;> rfl
    simp only [Word.Valid, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
      pending_eq, hsome]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, _, rfl, h2, h3⟩
    · rintro ⟨h1, β, rfl, h2, h3⟩
      exact ⟨h1, h2, h3⟩
  rw [e]
  refine .inter ?_ (.iUnion fun β => .inter (hout (measurableSet_singleton β))
    (.inter (.iInter fun i => ?_) (.const _)))
  · simp only [Set.ofPred_forall]
    exact .iInter fun j => .iInter fun _ =>
      (measurableSet_le measurable_const (hprio j)).inter
        (measurableSet_le (hprio j) measurable_const)
  · simp only [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (.iInter fun k => .iInter fun _ =>
        (measurableSet_lt (hprio _) (hprio k)).union
          ((measurableSet_eq_fun (hprio _) (hprio k)).inter (.const _))))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_isHistory (cap : ℕ) :
    MeasurableSet {g : d.Word | g.IsHistory cap} :=
  measurableSet_valid.inter (measurableSet_shape d fun s => connected d.rules s.failures ∧
    s.1 = neighbourhood d.rules s.failures ∧ s.count ≤ cap)

end SigmaModel.HistBalance
