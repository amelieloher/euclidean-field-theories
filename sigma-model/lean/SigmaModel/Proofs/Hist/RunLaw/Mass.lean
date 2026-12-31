module

public import SigmaModel.Defs.Hist.Hypotheses
public import SigmaModel.Proofs.Hist.RunLaw.Recursion
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSigma

/-!
# The finite word law has total mass one (for `HistoryRunLaw`, P2:L1823–1833, L1883)

The move count bounds the length of every supported experiment by the budget; hence the density
of the words, imposed successes included, integrates to one against the reference words.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryRunLaw

/-! ## The number of attempts -/

section Count

variable {X Y B J : Type} [Fintype X] [Fintype Y] [DecidableEq B] [Fintype J] [LinearOrder J]
  {n : ℕ} {block : X → B} {obs : Y → B} {rules : J → MoveRule X Y B block obs n}

omit [Fintype X] [Fintype Y] in
theorem length_add_card_le (A : Finset J) (w : List (Attempt rules)) (h : Adm A w) :
    w.length + (w.foldl step A).card ≤
      A.card + (w.map fun a => if a.2.isSome then (neighbours rules a.1).card else 0).sum := by
  induction w generalizing A with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha, h⟩ := h
    have hstep : (step A a).card + 1 ≤
        A.card + if a.2.isSome then (neighbours rules a.1).card else 0 := by
      obtain ⟨j, _ | mark⟩ := a
      · simp only [step, Option.isSome_none, Bool.false_eq_true, ite_false, add_zero]
        rw [Finset.card_erase_add_one ha]
      · simp only [step, Option.isSome_some, ite_true]
        have hj : j ∈ neighbours rules j := by
          classical
          exact Finset.mem_insert_self _ _
        have h1 := Finset.card_union_add_card_inter A (neighbours rules j)
        have h2 : 0 < (A ∩ neighbours rules j).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr ⟨ha, hj⟩⟩
        omega
    have := ih _ h
    simp only [List.length_cons, List.foldl_cons, List.map_cons, List.sum_cons]
    omega

omit [Fintype X] [Fintype Y] in
theorem sum_map_eq_sum_count (N : J → ℕ) (w : List (Attempt rules)) :
    (w.map fun a => if a.2.isSome then N a.1 else 0).sum =
      ∑ j, N j * (w.filter fun a => a.2.isSome && decide (a.1 = j)).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hcount : ∀ j, (List.filter (fun a => a.2.isSome && decide (a.1 = j)) (a :: w)).length =
        (w.filter fun a => a.2.isSome && decide (a.1 = j)).length +
          if a.1 = j then (if a.2.isSome then 1 else 0) else 0 := by
      intro j
      rw [List.filter_cons]
      by_cases h1 : a.2.isSome = true <;> by_cases h2 : a.1 = j <;> simp [h1, h2]
    simp only [List.map_cons, List.sum_cons, ih, hcount, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
    rw [add_comm]

end Count

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
theorem attempts_le_budget (h : RuleProperties d C P c₀ cPath) {r : State X Y n}
    (hr : r ∈ d.inputSupport) (w : List (Attempt d.rules)) (hw : SupportedWord r w)
    (ha : Adm Finset.univ w) : w.length + (w.foldl step Finset.univ).card ≤ d.budget := by
  have h1 := length_add_card_le _ w ha
  rw [sum_map_eq_sum_count (fun j => (neighbours d.rules j).card), Finset.card_univ] at h1
  have hC : 0 ≤ C := le_trans zero_le_one h.positive.1
  have hfail : ∀ j, ((w.filter fun a => a.2.isSome && decide (a.1 = j)).length : ℝ) ≤ C := by
    intro j
    obtain ⟨x, hx⟩ := (h.moving j).1
    refine le_trans ?_ ((h.runCount r hr w hw).2 x)
    refine Nat.cast_le.mpr (List.Sublist.length_le (List.monotone_filter_right _ ?_))
    intro a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
    exact ⟨ha.1, ha.2 ▸ hx⟩
  have h2 : ((∑ j, (neighbours d.rules j).card *
      (w.filter fun a => a.2.isSome && decide (a.1 = j)).length : ℕ) : ℝ) ≤
      ∑ j, C * ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hN : ((neighbours d.rules j).card : ℝ) ≤
        ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ) := by
      rw [Finset.cast_card]
      refine Finset.sum_le_sum fun k _ => ?_
      exact Nat.one_le_cast.mpr (Finset.card_pos.mpr (h.moving k).1)
    rw [Nat.cast_mul, mul_comm C]
    exact mul_le_mul hN (hfail j) (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have h3 : ((w.length + (w.foldl step Finset.univ).card : ℕ) : ℝ) ≤ (d.budget : ℝ) := by
    refine le_trans (Nat.cast_le.mpr h1) (le_trans ?_ h.cap.2.1)
    rw [Nat.cast_add, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact add_le_add le_rfl h2
  exact Nat.cast_le.mp h3

/-! ## The density of a word as a recursion -/

/-- The real density of one attempt. -/
noncomputable def factor (b : Bool) (a : Attempt d.rules) (z : State X Y n) : ℝ :=
  if b then (if a.2.isNone then 1 else 0)
  else match a.2 with
    | none => (d.rules a.1).pass z
    | some mark => (d.rules a.1).fail (z, mark)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem factor_nonneg (hr : ∀ j, (d.rules j).Normalized) (b : Bool) (a : Attempt d.rules)
    (z : State X Y n) : 0 ≤ factor b a z := by
  unfold factor
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · obtain ⟨j, _ | mark⟩ := a
    · exact ((hr j).2.2.2.2.2.2.2.1 z).1
    · exact (hr j).2.2.2.2.2.2.2.2.1 _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem ofReal_factor (b : Bool) (a : Attempt d.rules) (z : State X Y n) :
    ENNReal.ofReal (factor b a z) = stepDens b a z := by
  unfold factor stepDens
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨j, _ | mark⟩ := a <;> rfl
  · simp only [ite_true]
    split_ifs <;> simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem ofReal_prod_factor (hr : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ)) {m : ℕ}
    (f : Fin m → Attempt d.rules) (c : J → ℕ) (z : State X Y n) :
    ENNReal.ofReal (∏ i : Fin m, factor (decide (((f i).1, c (f i).1 +
        (((List.ofFn f).take i.val).filter fun a => a.1 = (f i).1).length + 1) ∈ F)) (f i)
          (runState z ((List.ofFn f).take i.val))) =
      runDens F c z (List.ofFn f) := by
  induction m generalizing c z with
  | zero => simp [runDens]
  | succ m ih =>
    rw [Fin.prod_univ_succ, ENNReal.ofReal_mul (factor_nonneg hr _ _ _), ofReal_factor,
      List.ofFn_succ, runDens]
    congr 1
    rw [← ih (fun i => f i.succ)]
    refine congrArg ENNReal.ofReal (Finset.prod_congr rfl fun i _ => ?_)
    have hc : c (f i.succ).1 + (((f 0 :: List.ofFn fun i => f i.succ).take i.succ.val).filter
          fun a => a.1 = (f i.succ).1).length =
        Function.update c (f 0).1 (c (f 0).1 + 1) (f i.succ).1 +
          (((List.ofFn fun i => f i.succ).take i.val).filter
            fun a => a.1 = (f i.succ).1).length := by
      rw [Fin.val_succ, List.take_succ_cons, List.filter_cons]
      by_cases h : (f 0).1 = (f i.succ).1
      · rw [← h]
        simp only [decide_true, ite_true, List.length_cons, Function.update_self]
        omega
      · simp only [h, decide_false, Bool.false_eq_true, ite_false,
          Function.update_of_ne (Ne.symm h)]
    rw [hc, Fin.val_succ, List.take_succ_cons]
    rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem ofReal_forwardDensity (hr : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ))
    (z : State X Y n) (g : d.Word) :
    ENNReal.ofReal (d.forwardDensity F z g) = runDens F (fun _ => 0) z g.attempts := by
  unfold Hist.Word.attempts
  rw [← ofReal_prod_factor hr]
  refine congrArg ENNReal.ofReal (Finset.prod_congr rfl fun i _ => ?_)
  simp only [zero_add]
  change _ = factor (decide (d.index g i ∈ F)) (g.attempt i)
    (runState z (g.attempts.take i.val))
  unfold factor
  by_cases h : d.index g i ∈ F
  · simp [h]
  · simp only [ite_eq_right h, decide_eq_false h, Bool.false_eq_true, ite_false]
    split <;> split <;> simp_all

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem measurable_forwardDensity_shape (hr : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ))
    (s : Shape J d.budget) :
    Measurable fun q : ((s.1 → ℝ) × Marks d.rules s) × State X Y n =>
      ENNReal.ofReal (d.forwardDensity F q.2 (⟨s, q.1⟩ : d.Word)) := by
  have hq : Measurable fun q : ((s.1 → ℝ) × Marks d.rules s) × State X Y n => (q.2, q.1.2) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have h := (measurable_runDens hr F (fun i => (s.2.2 i).1) (fun _ => 0)).comp hq
  refine (congrArg Measurable (funext fun q => ?_)).mp h
  exact (ofReal_forwardDensity hr F q.2 (⟨s, q.1⟩ : d.Word)).symm

/-! ## Measurability of the admissible words -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem measurable_priority (s : Shape J d.budget) (j : J) :
    Measurable fun x : (s.1 → ℝ) × Marks d.rules s =>
      Hist.Word.priority (⟨s, x⟩ : d.Word) j := by
  unfold Hist.Word.priority
  by_cases h : j ∈ s.1
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply (⟨j, h⟩ : s.1)).comp measurable_fst
  · simp only [dite_eq_right h]
    exact measurable_const

/-- The pending set, which depends on the marks only through the failure flags. -/
noncomputable def pend (d : StepData X Y (Site R R) J n) (s : Shape J d.budget)
    (β : Fin s.2.1.val → Bool) (k : ℕ) : Finset J :=
  ((List.ofFn fun i => ((s.2.2 i).1, β i)).take k).foldl
    (fun A q => if q.2 then A ∪ (neighbours d.rules q.1 ∩ s.1) else A.erase q.1) s.1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem pending_eq (s : Shape J d.budget) (x : (s.1 → ℝ) × Marks d.rules s) (k : ℕ) :
    Hist.Word.pending (⟨s, x⟩ : d.Word) k = pend d s (fun i => (x.2 i).isRight) k := by
  have he : (List.ofFn fun i => ((s.2.2 i).1, (x.2 i).isRight)) =
      (Hist.Word.attempts (⟨s, x⟩ : d.Word)).map fun a => (a.1, a.2.isSome) := by
    unfold Hist.Word.attempts
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    refine Prod.ext rfl ?_
    change (x.2 i).isRight = (x.2 i).getRight?.isSome
    cases x.2 i <;> rfl
  unfold pend Hist.Word.pending
  rw [he, ← List.map_take, List.foldl_map]
  congr 1
  funext A a
  obtain ⟨j, _ | mark⟩ := a <;> rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_valid (s : Shape J d.budget) :
    MeasurableSet {x : (s.1 → ℝ) × Marks d.rules s | Hist.Word.Valid (⟨s, x⟩ : d.Word)} := by
  let pr : J → (s.1 → ℝ) × Marks d.rules s → ℝ := fun j x =>
    Hist.Word.priority (⟨s, x⟩ : d.Word) j
  let Q : (Fin s.2.1.val → Bool) → (s.1 → ℝ) × Marks d.rules s → Prop := fun β x =>
    (∀ j ∈ s.1, 0 ≤ pr j x ∧ pr j x ≤ 1) ∧
    (∀ i : Fin s.2.1.val, (s.2.2 i).1 ∈ pend d s β i.val ∧ (β i = (s.2.2 i).2) ∧
      ∀ k ∈ pend d s β i.val, pr (s.2.2 i).1 x < pr k x ∨
        (pr (s.2.2 i).1 x = pr k x ∧ (s.2.2 i).1 ≤ k)) ∧
    pend d s β s.2.1.val = ∅
  have hpr : ∀ j, Measurable (pr j) := fun j => measurable_priority s j
  have hQ : ∀ β, MeasurableSet {x | Q β x} := by
    intro β
    refine measurableSet_setOfPred.mpr (Measurable.and ?_ (Measurable.and ?_ measurable_const))
    · refine Measurable.forall fun j => Measurable.imp measurable_const ?_
      exact (measurableSet_setOfPred.mp (measurableSet_le measurable_const (hpr j))).and
        (measurableSet_setOfPred.mp (measurableSet_le (hpr j) measurable_const))
    · refine Measurable.forall fun i => measurable_const.and (measurable_const.and ?_)
      refine Measurable.forall fun k => Measurable.imp measurable_const ?_
      exact (measurableSet_setOfPred.mp (measurableSet_lt (hpr _) (hpr _))).or
        ((measurableSet_setOfPred.mp (measurableSet_eq_fun (hpr _) (hpr _))).and
          measurable_const)
  let β : (s.1 → ℝ) × Marks d.rules s → (Fin s.2.1.val → Bool) := fun x i => (x.2 i).isRight
  have hβ : Measurable β := by
    refine Measurable.of_eval fun i => ?_
    have h : Measurable fun u : Unit ⊕ (d.rules (s.2.2 i).1).Mark => u.isRight :=
      measurable_fun_sum measurable_const measurable_const
    exact h.comp ((measurable_pi_apply i).comp measurable_snd)
  have he : {x : (s.1 → ℝ) × Marks d.rules s | Hist.Word.Valid (⟨s, x⟩ : d.Word)} =
      ⋃ b, β ⁻¹' {b} ∩ {x | Q b x} := by
    have hv : ∀ x, Hist.Word.Valid (⟨s, x⟩ : d.Word) ↔ Q (β x) x := by
      intro x
      have hs : ∀ i : Fin s.2.1.val,
          (Hist.Word.attempt (⟨s, x⟩ : d.Word) i).2.isSome = (x.2 i).isRight := by
        intro i
        change (x.2 i).getRight?.isSome = (x.2 i).isRight
        cases x.2 i <;> rfl
      unfold Hist.Word.Valid
      simp only [pending_eq, hs]
      rfl
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, hv]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨b, hb, h⟩ => hb ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun b => (hβ (MeasurableSet.singleton b)).inter (hQ b)

/-- The full words of the experiment. -/
def fullWords (d : StepData X Y (Site R R) J n) : Set d.Word :=
  {g | g.Valid ∧ g.1.1 = Finset.univ}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_fullWords : MeasurableSet (fullWords d) := by
  refine MovesMixture.measurableSet_sigma_iff.mpr fun s => ?_
  by_cases h : s.1 = Finset.univ
  · refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp (measurableSet_valid (d := d) s)
    exact (and_iff_left h).symm
  · refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp MeasurableSet.empty
    exact (iff_of_false not_false fun hx => h hx.2)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A word is full exactly when its priorities lie in the unit interval, its flags record the
failures, and it follows the order of the priorities. -/
theorem valid_iff_ordered (g : d.Word) (hg : g.1.1 = Finset.univ) :
    g.Valid ↔ (∀ j, 0 ≤ g.priority j ∧ g.priority j ≤ 1) ∧
      (∀ i, (g.attempt i).2.isSome = (g.1.2.2 i).2) ∧
      Ordered g.priority Finset.univ g.attempts := by
  have hp : ∀ k, g.pending k = (g.attempts.take k).foldl step Finset.univ := by
    intro k
    unfold Hist.Word.pending
    rw [hg]
    congr 1
    funext A a
    obtain ⟨j, _ | mark⟩ := a
    · rfl
    · simp only [step, Finset.inter_univ]
  unfold Hist.Word.Valid
  simp only [hp, hg, Finset.mem_univ, true_implies]
  rw [show g.attempts = List.ofFn g.attempt from rfl, ordered_ofFn]
  have hend : (List.ofFn g.attempt).take g.1.2.1.val = List.ofFn g.attempt :=
    List.take_of_length_le (le_of_eq List.length_ofFn)
  rw [hend]
  unfold Least
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun i => (h2 i).2.1, fun i => ⟨(h2 i).1, (h2 i).2.2⟩, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun i => ⟨(h3 i).1, h2 i, (h3 i).2⟩, h4⟩

/-! ## The total mass -/

instance : IsProbabilityMeasure priorityReference :=
  ⟨by simp [priorityReference]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem lintegral_fullWords (hr : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ))
    (z : State X Y n)
    (hz : ∀ w : List (Attempt d.rules), SupportedWord z w → Adm Finset.univ w →
      w.length + (w.foldl step Finset.univ).card ≤ d.budget) :
    ∫⁻ g in fullWords d, ENNReal.ofReal (d.forwardDensity F z g) ∂wordReference = 1 := by
  classical
  have hm : ∀ (j : J) (b : Bool), IsProbabilityMeasure (markRef d.rules j b) :=
    isProbability_markRef hr
  let H : d.Word → ℝ≥0∞ := (fullWords d).indicator fun g =>
    ENNReal.ofReal (d.forwardDensity F z g)
  have hmeas : ∀ s : Shape J d.budget, Measurable fun x : (s.1 → ℝ) × Marks d.rules s =>
      H ⟨s, x⟩ := by
    intro s
    have h1 : Measurable fun x : (s.1 → ℝ) × Marks d.rules s =>
        ENNReal.ofReal (d.forwardDensity F z (⟨s, x⟩ : d.Word)) := by
      have hq : Measurable fun x : (s.1 → ℝ) × Marks d.rules s => (z, x.2) :=
        measurable_const.prodMk measurable_snd
      have h := (measurable_runDens hr F (fun i => (s.2.2 i).1) (fun _ => 0)).comp hq
      refine (congrArg Measurable (funext fun x => ?_)).mp h
      exact (ofReal_forwardDensity hr F z (⟨s, x⟩ : d.Word)).symm
    exact (measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr
      (MovesMixture.measurableSet_sigma_iff.mp measurableSet_fullWords s) |>.mul h1 |>
      (congrArg Measurable (funext fun x => by
        by_cases hx : (⟨s, x⟩ : d.Word) ∈ fullWords d
        · simp [H, hx]
        · simp [H, hx])).mp
  have hsum : ∫⁻ g in fullWords d, ENNReal.ofReal (d.forwardDensity F z g) ∂wordReference =
      ∑ s : Shape J d.budget, ∫⁻ x, H ⟨s, x⟩
        ∂(Measure.pi fun _ : s.1 => priorityReference).prod
          (Measure.pi fun i => markRef d.rules (s.2.2 i).1 (s.2.2 i).2) := by
    rw [← lintegral_indicator measurableSet_fullWords]
    unfold wordReference
    rw [lintegral_sum_measure, tsum_fintype]
    exact Finset.sum_congr rfl fun s _ =>
      (MovesMixture.measurableEmbedding_sigmaMk s).lintegral_map H
  rw [hsum]
  unfold Shape
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (Finset.univ : Finset J)]
  rotate_left
  · intro A _ hA
    refine Finset.sum_eq_zero fun t _ => ?_
    have h0 : ∀ x : (A → ℝ) × Marks d.rules (A, t), H ⟨(A, t), x⟩ = 0 := fun x =>
      Set.indicator_of_notMem (fun hx => hA hx.2) _
    simp only [h0, lintegral_zero]
  · exact fun h => absurd (Finset.mem_univ _) h
  rw [Fintype.sum_sigma]
  let U := (Finset.univ : Finset J)
  let pr : (U → ℝ) → J → ℝ := fun p j => p ⟨j, Finset.mem_univ j⟩
  let ν : (m : ℕ) → (t : Fin m → J × Bool) →
      Measure ((i : Fin m) → Unit ⊕ (d.rules (t i).1).Mark) :=
    fun _ t => Measure.pi fun i => markRef d.rules (t i).1 (t i).2
  change ∑ m : Fin (d.budget + 1), ∑ t : Fin m.val → J × Bool,
    ∫⁻ x, H ⟨(U, ⟨m, t⟩), x⟩ ∂(Measure.pi fun _ : U => priorityReference).prod
      (ν m.val t) = 1
  have hν : ∀ (m : ℕ) (t : Fin m → J × Bool), IsProbabilityMeasure (ν m t) := fun m t => by
    have := fun i => hm (t i).1 (t i).2
    exact inferInstanceAs (IsProbabilityMeasure (Measure.pi fun i => markRef d.rules (t i).1
      (t i).2))
  have hprod : ∀ (m : Fin (d.budget + 1)) (t : Fin m.val → J × Bool),
      ∫⁻ x, H ⟨(U, ⟨m, t⟩), x⟩ ∂(Measure.pi fun _ : U => priorityReference).prod
        (ν m.val t) =
      ∫⁻ p, ∫⁻ u, H ⟨(U, ⟨m, t⟩), (p, u)⟩ ∂ν m.val t
        ∂Measure.pi fun _ : U => priorityReference := fun m t =>
    lintegral_prod _ (hmeas (U, ⟨m, t⟩)).aemeasurable
  have hin : ∀ (m : Fin (d.budget + 1)) (t : Fin m.val → J × Bool),
      Measurable fun p : U → ℝ => ∫⁻ u, H ⟨(U, ⟨m, t⟩), (p, u)⟩ ∂ν m.val t := fun m t =>
    (hmeas (U, ⟨m, t⟩)).lintegral_prod_right'
  simp only [hprod]
  simp only [← lintegral_finsetSum _ fun t _ => hin _ t]
  rw [← lintegral_finsetSum _ fun m _ => Finset.measurable_sum _ fun t _ => hin m t]
  have hcube : ∀ᵐ p ∂Measure.pi fun _ : U => priorityReference, ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval _ j).ae
      (ae_restrict_mem measurableSet_Icc)
  have hone : ∀ᵐ p ∂Measure.pi fun _ : U => priorityReference,
      ∑ m : Fin (d.budget + 1), ∑ t : Fin m.val → J × Bool,
        ∫⁻ u, H ⟨(U, ⟨m, t⟩), (p, u)⟩ ∂ν m.val t = 1 := by
    filter_upwards [hcube] with p hp
    have hw : ∀ (m : Fin (d.budget + 1)),
        ∑ t : Fin m.val → J × Bool, ∫⁻ u, H ⟨(U, ⟨m, t⟩), (p, u)⟩ ∂ν m.val t =
          wordInt (rules := d.rules) m.val
            (runW F (pr p) Finset.univ (fun _ => 0) z) := by
      intro m
      have hG : ∀ (k : ℕ) (s : Fin k → J),
          Measurable fun u : (i : Fin k) → Unit ⊕ (d.rules (s i)).Mark =>
            runW F (pr p) Finset.univ (fun _ => 0) z
              (List.ofFn fun i => (⟨s i, (u i).getRight?⟩ : Attempt d.rules)) := fun k s =>
        (measurable_runW hr F (pr p) s _ _).comp measurable_prodMk_left
      rw [← sum_lintegral_eq_wordInt hr _ hG]
      refine Finset.sum_congr rfl fun t _ => lintegral_congr_ae ?_
      have hbit : ∀ᵐ u ∂ν m.val t, ∀ i, (u i).isRight = (t i).2 := by
        have := fun i => hm (t i).1 (t i).2
        change ∀ᵐ u ∂Measure.pi fun i => markRef d.rules (t i).1 (t i).2,
          ∀ i, (u i).isRight = (t i).2
        refine ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
          (fun i => markRef d.rules (t i).1 (t i).2) i).ae
          (p := fun v : Unit ⊕ (d.rules (t i).1).Mark => v.isRight = (t i).2) ?_
        have hr' : Measurable fun v : Unit ⊕ (d.rules (t i).1).Mark => v.isRight :=
          measurable_fun_sum measurable_const measurable_const
        have hset : MeasurableSet {v : Unit ⊕ (d.rules (t i).1).Mark | v.isRight = (t i).2} :=
          hr' (MeasurableSet.singleton _)
        unfold markRef
        cases hb : (t i).2 <;>
          simp only [hb, Bool.false_eq_true, ite_true, ite_false] at hset ⊢
        · exact (ae_dirac_iff hset).mpr rfl
        · exact (ae_map_iff measurable_inr.aemeasurable hset).mpr
            (Filter.Eventually.of_forall fun _ => rfl)
      filter_upwards [hbit] with u hu
      let g : d.Word := ⟨(U, ⟨m, t⟩), (p, u)⟩
      have hpr : g.priority = pr p := funext fun j =>
        dite_eq_left (Finset.mem_univ j)
      have hflag : ∀ i, (g.attempt i).2.isSome = (g.1.2.2 i).2 := by
        intro i
        refine Eq.trans ?_ (hu i)
        change (u i).getRight?.isSome = (u i).isRight
        cases u i <;> rfl
      have hiff : g ∈ fullWords d ↔ Ordered (pr p) Finset.univ g.attempts := by
        change g.Valid ∧ g.1.1 = Finset.univ ↔ _
        rw [and_iff_left (show g.1.1 = Finset.univ from rfl), valid_iff_ordered g rfl, hpr]
        exact ⟨fun h => h.2.2, fun h => ⟨fun j => hp _, hflag, h⟩⟩
      change H g = runW F (pr p) Finset.univ (fun _ => 0) z g.attempts
      rw [runW_eq]
      by_cases h : g ∈ fullWords d
      · rw [ite_eq_left (hiff.mp h)]
        exact (Set.indicator_of_mem h _).trans (ofReal_forwardDensity hr F z g)
      · rw [ite_eq_right (mt hiff.mpr h)]
        exact Set.indicator_of_notMem h _
    simp only [hw]
    rw [Fin.sum_univ_eq_sum_range (fun m => wordInt (rules := d.rules) m
      (runW F (pr p) Finset.univ (fun _ => 0) z))]
    exact sum_wordInt_eq_one hr F (pr p) Finset.univ z d.budget hz d.budget []
      (fun k => k.elim0) trivial (by simp) _
  rw [lintegral_congr_ae hone, lintegral_const, one_mul, measure_univ]

end SigmaModel.HistoryRunLaw
