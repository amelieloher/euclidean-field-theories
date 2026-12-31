module

public import SigmaModel.Defs.Hist.Hypotheses
public import SigmaModel.Defs.Hist.Jets
public import SigmaModel.Proofs.Hist.JetInsertion.General

/-!
# HistoryJetInsertion: measurability of words, supports and collections

Measurability on the space of marked words of the inverse word, of the local weight, of the set
of histories and of the valid collections; finiteness of the history reference
(P2:L1781–1800, L1823–1837).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryJetInsertion

/-! ### Words -/

section Words

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- One inverse attempt, with the mark as a variable. -/
@[expose] def backStep (d : StepData X Y (Site R R) J n) (j : J)
    (x : Unit ⊕ (d.rules j).Mark) (z : State X Y n) : State X Y n :=
  (attemptMap (⟨j, x.getRight?⟩ : Attempt d.rules)).symm z

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_backStep (h : RuleProperties d C P c₀ cPath) (j : J) :
    Measurable fun p : (Unit ⊕ (d.rules j).Mark) × State X Y n => backStep d j p.1 p.2 := by
  have hm : Measurable fun q : (d.rules j).Mark × State X Y n =>
      ((d.rules j).map q.1).symm q.2 := (h.normalized j).2.2.2.2.2.1
  have he : (fun p : (Unit ⊕ (d.rules j).Mark) × State X Y n => backStep d j p.1 p.2) =
      Sum.elim (fun q : Unit × State X Y n => q.2)
        (fun q : (d.rules j).Mark × State X Y n => ((d.rules j).map q.1).symm q.2) ∘
        MeasurableEquiv.sumProdDistrib Unit (d.rules j).Mark (State X Y n) := by
    funext ⟨x, z⟩
    cases x <;> rfl
  rw [he]
  exact (measurable_snd.sumElim hm).comp (MeasurableEquiv.measurable _)

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_foldl_back (h : RuleProperties d C P c₀ cPath) {α : Type*}
    [MeasurableSpace α] {k : ℕ} (lab : Fin k → J)
    (mk : α → (i : Fin k) → Unit ⊕ (d.rules (lab i)).Mark) (hmk : Measurable mk)
    (l : List (Fin k)) (f : α → State X Y n) (hf : Measurable f) :
    Measurable fun a => l.foldl (fun z i => backStep d (lab i) (mk a i) z) (f a) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    exact (measurable_backStep h (lab i)).comp
      (((measurable_pi_apply i).comp hmk).prodMk hf)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem foldl_back_ofFn (g : d.Word) (l : List (Fin g.1.2.1.val)) (z : State X Y n) :
    (l.map g.attempt).foldl (fun z a => (attemptMap a).symm z) z =
      l.foldl (fun z i => backStep d (g.1.2.2 i).1 (g.2.2 i) z) z := by
  rw [List.foldl_map]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem preTest_eq (g : d.Word) (r : State X Y n) (i : ℕ) :
    d.preTest g r i = ((List.finRange g.1.2.1.val).drop i).reverse.foldl
      (fun z k => backStep d (g.1.2.2 k).1 (g.2.2 k) z) r := by
  unfold StepData.preTest
  rw [← foldl_back_ofFn, List.map_reverse, List.map_drop]
  unfold Hist.Word.attempts
  rw [List.ofFn_eq_map]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem undo_eq (g : d.Word) (r : State X Y n) :
    g.undo r = (List.finRange g.1.2.1.val).reverse.foldl
      (fun z k => backStep d (g.1.2.2 k).1 (g.2.2 k) z) r := by
  unfold Hist.Word.undo
  rw [← foldl_back_ofFn, List.map_reverse]
  unfold Hist.Word.attempts
  rw [List.ofFn_eq_map]

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_word_undo (h : RuleProperties d C P c₀ cPath) :
    Measurable fun p : State X Y n × d.Word => p.2.undo p.1 := by
  refine measurable_prod_sigma fun s => ?_
  simp only [undo_eq]
  exact measurable_foldl_back h (fun k => (s.2.2 k).1)
    (fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) => p.2.2)
    measurable_snd.snd (List.finRange s.2.1.val).reverse _ measurable_fst

/-- The inverse area Jacobian of one attempt. -/
@[expose] noncomputable def jacFactor (d : StepData X Y (Site R R) J n) (a : Attempt d.rules)
    (z : State X Y n) : ℝ :=
  match a.2 with
  | none => 1
  | some mark => d.invJac a.1 mark z

/-- The selection density of one attempt. -/
@[expose] def densFactor (d : StepData X Y (Site R R) J n) (a : Attempt d.rules)
    (z : State X Y n) : ℝ :=
  match a.2 with
  | none => (d.rules a.1).pass z
  | some mark => (d.rules a.1).fail (z, mark)

omit [Fintype J] [LinearOrder J] [NeZero R] in
theorem measurable_jacFactor (hs : RuleSmooth d C P) (j : J) :
    Measurable fun p : (Unit ⊕ (d.rules j).Mark) × State X Y n =>
      jacFactor d ⟨j, p.1.getRight?⟩ p.2 := by
  have he : (fun p : (Unit ⊕ (d.rules j).Mark) × State X Y n =>
      jacFactor d ⟨j, p.1.getRight?⟩ p.2) =
      Sum.elim (fun _ : Unit × State X Y n => (1 : ℝ))
        (fun q : (d.rules j).Mark × State X Y n => d.invJac j q.1 q.2) ∘
        MeasurableEquiv.sumProdDistrib Unit (d.rules j).Mark (State X Y n) := by
    funext ⟨x, z⟩
    cases x <;> rfl
  rw [he]
  exact (measurable_const.sumElim (hs.jacMeasurable _)).comp (MeasurableEquiv.measurable _)

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_densFactor (h : RuleProperties d C P c₀ cPath) (j : J) :
    Measurable fun p : (Unit ⊕ (d.rules j).Mark) × State X Y n =>
      densFactor d ⟨j, p.1.getRight?⟩ p.2 := by
  have hf : Measurable (d.rules j).fail := (h.normalized _).2.2.2.1
  have hp : Measurable (d.rules j).pass := (h.normalized _).2.2.1
  have he : (fun p : (Unit ⊕ (d.rules j).Mark) × State X Y n =>
      densFactor d ⟨j, p.1.getRight?⟩ p.2) =
      Sum.elim (fun q : Unit × State X Y n => (d.rules j).pass q.2)
        (fun q : (d.rules j).Mark × State X Y n => (d.rules j).fail (q.2, q.1)) ∘
        MeasurableEquiv.sumProdDistrib Unit (d.rules j).Mark (State X Y n) := by
    funext ⟨x, z⟩
    cases x <;> rfl
  rw [he]
  exact ((hp.comp measurable_snd).sumElim
    (hf.comp (measurable_snd.prodMk measurable_fst))).comp (MeasurableEquiv.measurable _)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem localWeight_eq (g : d.Word) (r : State X Y n) :
    d.localWeight g r =
      (∏ i, jacFactor d (g.attempt i) (d.preTest g r (i.val + 1))) *
      (∏ i : Fin g.1.2.1.val,
        if (∀ j : Fin g.1.2.1.val, i < j → (g.1.2.2 j).1 ≠ (g.1.2.2 i).1) then 1
        else densFactor d (g.attempt i) (d.preTest g r i.val)) *
      ∏ z ∈ d.cutoffsFor g, d.cutoff z (g.undo r) := by
  unfold StepData.localWeight
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) rfl
  · unfold StepData.jacobian
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold jacFactor
    cases (g.attempt i).2 <;> rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    have key : d.attemptDensity g r i = densFactor d (g.attempt i) (d.preTest g r i.val) := by
      unfold StepData.attemptDensity densFactor
      cases (g.attempt i).2 <;> rfl
    unfold StepData.last
    by_cases hl : ∀ j : Fin g.1.2.1.val, i < j → (g.1.2.2 j).1 ≠ (g.1.2.2 i).1
    · have hl' : ∀ j : Fin g.1.2.1.val, i < j → (g.attempt j).1 ≠ (g.attempt i).1 := hl
      rw [ite_eq_left hl, ite_eq_left hl']
    · have hl' : ¬∀ j : Fin g.1.2.1.val, i < j → (g.attempt j).1 ≠ (g.attempt i).1 := hl
      rw [ite_eq_right hl, ite_eq_right hl', key]

theorem measurable_localWeight (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (r : State X Y n) : Measurable fun g : d.Word => d.localWeight g r := by
  refine measurable_sigma_iff.mpr fun s => ?_
  have hpre : ∀ i : ℕ, Measurable fun q : (s.1 → ℝ) × Marks d.rules s =>
      d.preTest (⟨s, q⟩ : d.Word) r i := by
    intro i
    simp only [preTest_eq]
    exact measurable_foldl_back h (fun k => (s.2.2 k).1)
      (fun q : (s.1 → ℝ) × Marks d.rules s => q.2) measurable_snd
      ((List.finRange s.2.1.val).drop i).reverse _ measurable_const
  have hmk : ∀ i : Fin s.2.1.val,
      Measurable fun q : (s.1 → ℝ) × Marks d.rules s => q.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  have he : (fun q : (s.1 → ℝ) × Marks d.rules s => d.localWeight (⟨s, q⟩ : d.Word) r) =
      fun q => (∏ i : Fin s.2.1.val, jacFactor d ⟨(s.2.2 i).1, (q.2 i).getRight?⟩
          (d.preTest (⟨s, q⟩ : d.Word) r (i.val + 1))) *
        (∏ i : Fin s.2.1.val,
          if (∀ j : Fin s.2.1.val, i < j → (s.2.2 j).1 ≠ (s.2.2 i).1) then 1
          else densFactor d ⟨(s.2.2 i).1, (q.2 i).getRight?⟩
            (d.preTest (⟨s, q⟩ : d.Word) r i.val)) *
        ∏ z ∈ Finset.univ.filter (fun z => (d.cutoffPatch z ∩
            s.failures.biUnion fun j => (d.rules j).moving).Nonempty),
          d.cutoff z (Hist.Word.undo (⟨s, q⟩ : d.Word) r) := by
    funext q
    exact localWeight_eq (⟨s, q⟩ : d.Word) r
  rw [he]
  refine Measurable.mul (Measurable.mul ?_ ?_) ?_
  · refine Finset.measurable_prod _ fun i _ => ?_
    exact (measurable_jacFactor hs (s.2.2 i).1).comp ((hmk i).prodMk (hpre (i.val + 1)))
  · refine Finset.measurable_prod _ fun i _ => ?_
    split
    · exact measurable_const
    · exact (measurable_densFactor h (s.2.2 i).1).comp ((hmk i).prodMk (hpre i.val))
  · have hu : Measurable fun q : (s.1 → ℝ) × Marks d.rules s =>
        Hist.Word.undo (⟨s, q⟩ : d.Word) r := by
      have := (measurable_word_undo (d := d) h).comp
        (measurable_const.prodMk (measurableEmbedding_sigmaMk s).measurable :
          Measurable fun q : (s.1 → ℝ) × Marks d.rules s => (r, (⟨s, q⟩ : d.Word)))
      exact this
    exact Finset.measurable_prod _ fun z _ => (h.cutoff z).1.comp hu

/-! ### Histories -/

/-- The pending labels, read from the pattern of failures. -/
private noncomputable def pendingOf (d : StepData X Y (Site R R) J n) (s : Shape J d.budget)
    (b : Fin s.2.1.val → Bool) (k : ℕ) : Finset J :=
  ((List.finRange s.2.1.val).take k).foldl (fun A i =>
    if b i then A ∪ (neighbours d.rules (s.2.2 i).1 ∩ s.1) else A.erase (s.2.2 i).1) s.1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem pending_eq (s : Shape J d.budget) (q : (s.1 → ℝ) × Marks d.rules s) (k : ℕ) :
    Hist.Word.pending (⟨s, q⟩ : d.Word) k = pendingOf d s (fun i => (q.2 i).isRight) k := by
  unfold Hist.Word.pending Hist.Word.attempts pendingOf
  rw [List.ofFn_eq_map, ← List.map_take, List.foldl_map]
  congr 1
  funext A i
  have key : Hist.Word.attempt (⟨s, q⟩ : d.Word) i =
      (⟨(s.2.2 i).1, (q.2 i).getRight?⟩ : Attempt d.rules) := rfl
  generalize Hist.Word.attempt (⟨s, q⟩ : d.Word) i = a at key ⊢
  subst key
  change _ = if (q.2 i).isRight then A ∪ (neighbours d.rules (s.2.2 i).1 ∩ s.1)
    else A.erase (s.2.2 i).1
  cases q.2 i <;> rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_isHistory (cap : ℕ) :
    MeasurableSet {g : d.Word | g.IsHistory cap} := by
  refine measurableSet_sigma_iff.mpr fun s => ?_
  change MeasurableSet {q : (s.1 → ℝ) × Marks d.rules s |
    Hist.Word.IsHistory cap (⟨s, q⟩ : d.Word)}
  have hprio : ∀ j, Measurable fun q : (s.1 → ℝ) × Marks d.rules s =>
      Hist.Word.priority (⟨s, q⟩ : d.Word) j := by
    intro j
    unfold Hist.Word.priority
    by_cases hj : j ∈ s.1
    · simp only [dite_eq_left hj]
      exact (measurable_pi_apply (X := fun _ : s.1 => ℝ) ⟨j, hj⟩).comp measurable_fst
    · simp only [dite_eq_right hj]
      exact measurable_const
  have hflag : ∀ i : Fin s.2.1.val,
      Measurable fun q : (s.1 → ℝ) × Marks d.rules s => (q.2 i).isRight := by
    intro i
    have : Measurable (Sum.isRight : Unit ⊕ (d.rules (s.2.2 i).1).Mark → Bool) := by
      have he : (Sum.isRight : Unit ⊕ (d.rules (s.2.2 i).1).Mark → Bool) =
          Sum.elim (fun _ => false) (fun _ => true) := by
        funext x
        cases x <;> rfl
      rw [he]
      exact measurable_const.sumElim measurable_const
    exact this.comp ((measurable_pi_apply i).comp measurable_snd)
  have hb : ∀ b : Fin s.2.1.val → Bool, MeasurableSet
      {q : (s.1 → ℝ) × Marks d.rules s | (fun i => (q.2 i).isRight) = b} := by
    intro b
    exact (Measurable.of_eval hflag) (MeasurableSet.singleton b)
  have hV : MeasurableSet {q : (s.1 → ℝ) × Marks d.rules s |
      Hist.Word.Valid (⟨s, q⟩ : d.Word)} := by
    have hp1 : MeasurableSet {q : (s.1 → ℝ) × Marks d.rules s |
        ∀ j ∈ s.1, 0 ≤ Hist.Word.priority (⟨s, q⟩ : d.Word) j ∧
          Hist.Word.priority (⟨s, q⟩ : d.Word) j ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_le measurable_const (hprio j)).inter
          (measurableSet_le (hprio j) measurable_const)
    have hp2 : ∀ (b : Fin s.2.1.val → Bool) (i : Fin s.2.1.val),
        MeasurableSet {q : (s.1 → ℝ) × Marks d.rules s |
          (s.2.2 i).1 ∈ pendingOf d s b i.val ∧ b i = (s.2.2 i).2 ∧
          ∀ k ∈ pendingOf d s b i.val,
            Hist.Word.priority (⟨s, q⟩ : d.Word) (s.2.2 i).1 <
                Hist.Word.priority (⟨s, q⟩ : d.Word) k ∨
              (Hist.Word.priority (⟨s, q⟩ : d.Word) (s.2.2 i).1 =
                Hist.Word.priority (⟨s, q⟩ : d.Word) k ∧ (s.2.2 i).1 ≤ k)} := by
      intro b i
      refine measurableSet_setOfPred.mpr (Measurable.and measurable_const
        (Measurable.and measurable_const (Measurable.forall fun k =>
          Measurable.imp measurable_const (Measurable.or ?_ (Measurable.and ?_
            measurable_const)))))
      · exact measurableSet_setOfPred.mp (measurableSet_lt (hprio _) (hprio _))
      · exact measurableSet_setOfPred.mp (measurableSet_eq_fun (hprio _) (hprio _))
    have he : {q : (s.1 → ℝ) × Marks d.rules s | Hist.Word.Valid (⟨s, q⟩ : d.Word)} =
        ⋃ b : Fin s.2.1.val → Bool, {q | (fun i => (q.2 i).isRight) = b} ∩
          ({q | ∀ j ∈ s.1, 0 ≤ Hist.Word.priority (⟨s, q⟩ : d.Word) j ∧
              Hist.Word.priority (⟨s, q⟩ : d.Word) j ≤ 1} ∩
            ((⋂ i : Fin s.2.1.val, {q : (s.1 → ℝ) × Marks d.rules s |
              (s.2.2 i).1 ∈ pendingOf d s b i.val ∧ b i = (s.2.2 i).2 ∧
              ∀ k ∈ pendingOf d s b i.val,
                Hist.Word.priority (⟨s, q⟩ : d.Word) (s.2.2 i).1 <
                    Hist.Word.priority (⟨s, q⟩ : d.Word) k ∨
                  (Hist.Word.priority (⟨s, q⟩ : d.Word) (s.2.2 i).1 =
                    Hist.Word.priority (⟨s, q⟩ : d.Word) k ∧ (s.2.2 i).1 ≤ k)}) ∩
              {_q | pendingOf d s b s.2.1.val = ∅})) := by
      have hval : ∀ q : (s.1 → ℝ) × Marks d.rules s,
          Hist.Word.Valid (⟨s, q⟩ : d.Word) ↔
            (∀ j ∈ s.1, 0 ≤ Hist.Word.priority (⟨s, q⟩ : d.Word) j ∧
              Hist.Word.priority (⟨s, q⟩ : d.Word) j ≤ 1) ∧
            (∀ i : Fin s.2.1.val,
              (s.2.2 i).1 ∈ pendingOf d s (fun i => (q.2 i).isRight) i.val ∧
              (q.2 i).isRight = (s.2.2 i).2 ∧
              ∀ k ∈ pendingOf d s (fun i => (q.2 i).isRight) i.val,
                Hist.Word.priority (⟨s, q⟩ : d.Word) (s.2.2 i).1 <
                    Hist.Word.priority (⟨s, q⟩ : d.Word) k ∨
                  (Hist.Word.priority (⟨s, q⟩ : d.Word) (s.2.2 i).1 =
                    Hist.Word.priority (⟨s, q⟩ : d.Word) k ∧ (s.2.2 i).1 ≤ k)) ∧
            pendingOf d s (fun i => (q.2 i).isRight) s.2.1.val = ∅ := by
        intro q
        unfold Hist.Word.Valid
        simp only [pending_eq]
        refine and_congr Iff.rfl (and_congr (forall_congr' fun i => ?_) Iff.rfl)
        have h1 : (Hist.Word.attempt (⟨s, q⟩ : d.Word) i).2.isSome = (q.2 i).isRight := by
          have : ∀ x : Unit ⊕ (d.rules (s.2.2 i).1).Mark, x.getRight?.isSome = x.isRight :=
            fun x => by cases x <;> rfl
          exact this (q.2 i)
        change _ ∧ _ = _ ∧ _ ↔ _
        rw [h1]
        exact Iff.rfl
      ext q
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [hval]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨_, rfl, h1, h2, h3⟩
      · rintro ⟨b, rfl, h1, h2, h3⟩
        exact ⟨h1, h2, h3⟩
    rw [he]
    exact MeasurableSet.iUnion fun b => (hb b).inter (hp1.inter
      ((MeasurableSet.iInter fun i => hp2 b i).inter (MeasurableSet.const _)))
  change MeasurableSet ({q : (s.1 → ℝ) × Marks d.rules s |
      Hist.Word.Valid (⟨s, q⟩ : d.Word)} ∩
    ({_q | connected d.rules s.failures} ∩
      ({_q | s.1 = neighbourhood d.rules s.failures} ∩ {_q | s.count ≤ cap})))
  exact hV.inter (MeasurableSet.inter (MeasurableSet.const _)
    (MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.const _)))

omit [DecidableEq X] [DecidableEq Y] in
theorem isFiniteMeasure_historyReference (h : RuleProperties d C P c₀ cPath) :
    IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
  have hm : ∀ (s : Shape J d.budget) (i : Fin s.2.1.val),
      IsFiniteMeasure (markReference (rules := d.rules) s i) := by
    intro s i
    have := (h.normalized (s.2.2 i).1).1
    unfold markReference
    split <;> infer_instance
  have hp : IsFiniteMeasure priorityReference := by
    unfold priorityReference
    exact isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have : IsFiniteMeasure (wordReference (rules := d.rules) (budget := d.budget)) := by
    unfold wordReference
    rw [Measure.sum_fintype]
    infer_instance
  unfold historyReference
  infer_instance

/-! ### Collections -/

/-- The labels of the word in a slot, empty for an empty slot. -/
@[expose] def slotLabels (x : Unit ⊕ d.Word) : Finset J :=
  Sum.elim (fun _ => ∅) (fun g => g.1.1) x

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurableSet_word_shape (p : Shape J d.budget → Prop) :
    MeasurableSet {g : d.Word | p g.1} :=
  measurableSet_sigma_iff.mpr fun s => MeasurableSet.const (p s)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurableSet_slotLabels (A : Finset J) :
    MeasurableSet {x : Unit ⊕ d.Word | slotLabels x = A} := by
  refine measurableSet_sum_iff.mpr ⟨?_, ?_⟩
  · exact MeasurableSet.const ((∅ : Finset J) = A)
  · exact measurableSet_word_shape fun s => s.1 = A

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
theorem measurableSet_slots_disjoint {α : Type*} [MeasurableSpace α] {f g : α → Unit ⊕ d.Word}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a | Disjoint (slotLabels (f a)) (slotLabels (g a))} := by
  refine measurableSet_of_countable_value (f := fun a => slotLabels (f a))
    (p := fun A a => Disjoint A (slotLabels (g a)))
    (fun A => hf (measurableSet_slotLabels A)) fun A => ?_
  exact measurableSet_of_countable_value (f := fun a => slotLabels (g a))
    (p := fun B _ => Disjoint A B)
    (fun B => hg (measurableSet_slotLabels B)) fun B => MeasurableSet.const _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurableSet_slot {p : d.Word → Prop} (hp : MeasurableSet {g | p g}) :
    MeasurableSet {x : Unit ⊕ d.Word | ∀ g, x = Sum.inr g → p g} := by
  refine measurableSet_sum_iff.mpr ⟨?_, ?_⟩
  · have : Sum.inl (β := d.Word) ⁻¹' {x : Unit ⊕ d.Word | ∀ g, x = Sum.inr g → p g} =
        Set.univ := by
      ext
      simp
    rw [this]
    exact MeasurableSet.univ
  · have : Sum.inr (α := Unit) ⁻¹' {x : Unit ⊕ d.Word | ∀ g, x = Sum.inr g → p g} =
        {g | p g} := by
      ext
      simp
    rw [this]
    exact hp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_valid :
    MeasurableSet {γ : d.Collection | Collection.Valid d.cap γ} := by
  have he : {γ : d.Collection | Collection.Valid d.cap γ} =
      {γ : d.Collection | ∀ j g, γ j = Sum.inr g →
        g.IsHistory d.cap ∧ j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} ∩
      {γ : d.Collection | ∀ j k, j ≠ k → Disjoint (slotLabels (γ j)) (slotLabels (γ k))} := by
    ext γ
    refine and_congr_right fun _ => ?_
    constructor
    · intro h j k hjk
      rcases hj : γ j with _ | g
      · exact Finset.disjoint_empty_left _
      rcases hk : γ k with _ | g'
      · exact Finset.disjoint_empty_right _
      exact h j k g g' hjk hj hk
    · intro h j k g g' hjk hj hk
      have := h j k hjk
      rw [hj, hk] at this
      exact this
  rw [he]
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.ofPred_forall (ι := J)]
    refine MeasurableSet.iInter fun j => ?_
    exact (measurable_pi_apply (X := fun _ : J => Unit ⊕ d.Word) j)
      (measurableSet_slot (d := d)
        (p := fun g => g.IsHistory d.cap ∧ j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k)
        ((measurableSet_isHistory d.cap).inter (measurableSet_word_shape fun s =>
          j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k)))
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ =>
        measurableSet_slots_disjoint (measurable_pi_apply j) (measurable_pi_apply k)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_collection_insert :
    Measurable fun p : d.Collection × d.Word => Collection.insert p.1 p.2 := by
  refine measurable_prod_sigma fun s => ?_
  unfold Hist.Collection.insert
  by_cases hf : s.failures.Nonempty
  · simp only [dite_eq_left hf]
    refine Measurable.of_eval fun k => ?_
    by_cases hk : k = s.failures.min' hf
    · subst hk
      simp only [Function.update_self]
      exact measurable_inr.comp
        ((measurableEmbedding_sigmaMk s).measurable.comp measurable_snd)
    · simp only [Function.update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_fst
  · simp only [dite_eq_right hf]
    exact measurable_fst

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mem_memberList {γ : d.Collection} {g : d.Word} :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  unfold memberList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨j, Sum.getRight?_eq_some_iff.mp hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, by rw [hj]; rfl⟩
    rw [Finset.mem_sort]
    simp [members, hj]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The words of a collection listed label by label. -/
theorem memberList_eq_filterMap (γ : d.Collection) :
    memberList γ = (Finset.univ : Finset J).sort.filterMap fun j => (γ j).getRight? := by
  unfold memberList
  have h : (members γ).sort = (Finset.univ : Finset J).sort.filter fun j => (γ j).isRight := by
    refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _)
      ((Finset.pairwise_sort _ _).filter _) ?_
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((Finset.sort_nodup _ _).filter _)).mpr fun j => ?_
    simp [members]
  rw [h, List.filterMap_filter]
  refine List.filterMap_congr fun j _ => ?_
  cases γ j <;> rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- The undone state is measurable in the state and the collection. -/
theorem measurable_collection_undo (h : RuleProperties d C P c₀ cPath) :
    Measurable fun p : State X Y n × d.Collection => Collection.undo p.2 p.1 := by
  have key : ∀ l : List J, ∀ F : State X Y n × d.Collection → State X Y n, Measurable F →
      Measurable fun p : State X Y n × d.Collection =>
        (l.filterMap fun j => (p.2 j).getRight?).foldl (fun z g => g.undo z) (F p) := by
    intro l
    induction l with
    | nil => exact fun F hF => hF
    | cons j l ih =>
      intro F hF
      have hstep : Measurable fun q : State X Y n × (Unit ⊕ d.Word) =>
          Sum.elim (fun _ => q.1) (fun g => g.undo q.1) q.2 := by
        have h1 : Measurable fun q : State X Y n × Unit => q.1 := measurable_fst
        have h2 : Measurable fun q : State X Y n × d.Word => q.2.undo q.1 :=
          measurable_word_undo h
        have hc := (h1.sumElim h2).comp
          (MeasurableEquiv.prodSumDistrib (State X Y n) Unit d.Word).measurable
        have he : (fun q : State X Y n × (Unit ⊕ d.Word) =>
            Sum.elim (fun _ => q.1) (fun g => g.undo q.1) q.2) =
            Sum.elim (fun q : State X Y n × Unit => q.1)
              (fun q : State X Y n × d.Word => q.2.undo q.1) ∘
              MeasurableEquiv.prodSumDistrib (State X Y n) Unit d.Word := by
          funext q
          obtain ⟨s, u | g⟩ := q <;> rfl
        rw [he]
        exact hc
      have h' := ih _ (hstep.comp (hF.prodMk ((measurable_pi_apply j).comp measurable_snd)))
      have he : (fun p : State X Y n × d.Collection =>
          ((j :: l).filterMap fun j => (p.2 j).getRight?).foldl (fun z g => g.undo z) (F p)) =
          fun p => (l.filterMap fun j => (p.2 j).getRight?).foldl (fun z g => g.undo z)
            (Sum.elim (fun _ => F p) (fun g => g.undo (F p)) (p.2 j)) := by
        funext p
        rcases hj : p.2 j with u | g <;> simp [hj]
      rw [he]
      exact h'
  simp only [Hist.Collection.undo, memberList_eq_filterMap]
  exact key _ _ measurable_fst

end Words

end SigmaModel.HistoryJetInsertion
