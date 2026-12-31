module

public import SigmaModel.Defs.Hist.Weights

/-!
# One attempt of the finite word law (for `HistoryRunLaw`, P2:L1781, L1823–1833)

The experiment read as a recursion on lists of attempts: the pending set, the admissibility of
a word for given priorities, the density of a word with imposed successes, and the joint
measurability of these in the initial state and the marks.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryRunLaw

variable {X Y B J : Type} [Fintype X] [Fintype Y] [DecidableEq B] [Fintype J] [LinearOrder J]
  {n : ℕ} {block : X → B} {obs : Y → B} {rules : J → MoveRule X Y B block obs n}

/-- The pending set after one attempt, when every label is selected. -/
noncomputable def step (A : Finset J) (a : Attempt rules) : Finset J :=
  match a.2 with
  | none => A.erase a.1
  | some _ => A ∪ neighbours rules a.1

/-- The label `j` is the pending label of least priority. -/
def Least (p : J → ℝ) (A : Finset J) (j : J) : Prop :=
  j ∈ A ∧ ∀ k ∈ A, p j < p k ∨ (p j = p k ∧ j ≤ k)

/-- The word takes the pending labels in the order of the priorities and ends the experiment. -/
def Ordered (p : J → ℝ) : Finset J → List (Attempt rules) → Prop
  | A, [] => A = ∅
  | A, a :: w => Least p A a.1 ∧ Ordered p (step A a) w

/-- Density of one attempt; `b` says that success is imposed. -/
noncomputable def stepDens (b : Bool) (a : Attempt rules) (z : Config X n × Config Y n) :
    ℝ≥0∞ :=
  if b then (if a.2.isNone then 1 else 0)
  else ENNReal.ofReal (match a.2 with
    | none => (rules a.1).pass z
    | some mark => (rules a.1).fail (z, mark))

/-- Density of a word, with `c` counting the earlier attempts at each label. -/
noncomputable def runDens (F : Finset (J × ℕ)) :
    (J → ℕ) → Config X n × Config Y n → List (Attempt rules) → ℝ≥0∞
  | _, _, [] => 1
  | c, z, a :: w => stepDens (decide ((a.1, c a.1 + 1) ∈ F)) a z *
      runDens F (Function.update c a.1 (c a.1 + 1)) (attemptMap a z) w

open Classical in
/-- Density of a word together with the admissibility of its order. -/
noncomputable def runW (F : Finset (J × ℕ)) (p : J → ℝ) :
    Finset J → (J → ℕ) → Config X n × Config Y n → List (Attempt rules) → ℝ≥0∞
  | A, _, _, [] => if A = ∅ then 1 else 0
  | A, c, z, a :: w => if Least p A a.1 then
      stepDens (decide ((a.1, c a.1 + 1) ∈ F)) a z *
        runW F p (step A a) (Function.update c a.1 (c a.1 + 1)) (attemptMap a z) w
    else 0

omit [Fintype X] [Fintype Y] in
open Classical in
theorem runW_eq (F : Finset (J × ℕ)) (p : J → ℝ) (A : Finset J) (c : J → ℕ)
    (z : Config X n × Config Y n) (w : List (Attempt rules)) :
    runW F p A c z w = if Ordered p A w then runDens F c z w else 0 := by
  induction w generalizing A c z with
  | nil =>
    simp only [runW, Ordered, runDens]
    by_cases h : A = ∅ <;> simp [h]
  | cons a w ih =>
    simp only [runW, Ordered, runDens, ih]
    by_cases h₁ : Least p A a.1
    · by_cases h₂ : Ordered p (step A a) w
      · simp [h₁, h₂]
      · simp [h₁, h₂]
    · simp [h₁]

omit [Fintype X] [Fintype Y] in
theorem ordered_ofFn (p : J → ℝ) {m : ℕ} (f : Fin m → Attempt rules) (A : Finset J) :
    Ordered p A (List.ofFn f) ↔
      (∀ i : Fin m, Least p (((List.ofFn f).take i.val).foldl step A) (f i).1) ∧
        (List.ofFn f).foldl step A = ∅ := by
  induction m generalizing A with
  | zero => simp [Ordered]
  | succ m ih =>
    rw [Fin.forall_fin_succ]
    simp only [List.ofFn_succ, Ordered, ih, Fin.val_zero, List.take_zero, List.foldl_nil,
      Fin.val_succ, List.take_succ_cons, List.foldl_cons, and_assoc]

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] in
theorem supportedWord_cons {z : Config X n × Config Y n} {a : Attempt rules}
    {w : List (Attempt rules)} :
    SupportedWord z (a :: w) ↔ Supported a z ∧ SupportedWord (attemptMap a z) w := by
  unfold SupportedWord
  constructor
  · intro h
    refine ⟨?_, fun k => ?_⟩
    · simpa [runState] using h ⟨0, by simp⟩
    · simpa [runState] using h ⟨k.val + 1, by simp⟩
  · rintro ⟨h₀, h⟩ ⟨k, hk⟩
    cases k with
    | zero => simpa [runState] using h₀
    | succ k => simpa [runState] using h ⟨k, by simpa using hk⟩

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] in
theorem supported_of_stepDens {b : Bool} {a : Attempt rules} {z : Config X n × Config Y n}
    (h : stepDens b a z ≠ 0) : Supported a z := by
  obtain ⟨j, _ | mark⟩ := a
  · trivial
  · cases b
    · simp only [stepDens, Bool.false_eq_true, ite_false] at h
      exact subset_closure (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h))
    · simp [stepDens] at h

omit [Fintype X] [Fintype Y] [Fintype J] in
theorem supportedWord_of_runDens {F : Finset (J × ℕ)} {c : J → ℕ}
    {z : Config X n × Config Y n} {w : List (Attempt rules)} (h : runDens F c z w ≠ 0) :
    SupportedWord z w := by
  induction w generalizing c z with
  | nil => exact fun k => k.elim0
  | cons a w ih =>
    rw [runDens, mul_ne_zero_iff] at h
    exact supportedWord_cons.mpr ⟨supported_of_stepDens h.1, ih h.2⟩

/-! ## Measurability -/

theorem measurable_sum_prod {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {f : (α ⊕ β) × γ → δ}
    (h₁ : Measurable fun q : α × γ => f (Sum.inl q.1, q.2))
    (h₂ : Measurable fun q : β × γ => f (Sum.inr q.1, q.2)) : Measurable f := by
  have h : Measurable (f ∘ (MeasurableEquiv.sumProdDistrib α β γ).symm) :=
    measurable_fun_sum h₁ h₂
  exact (MeasurableEquiv.measurable_comp_iff _).mp h

variable (hr : ∀ j, (rules j).Normalized)
include hr

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] in
theorem measurable_map_mark (j : J) :
    Measurable fun q : (rules j).Mark × (Config X n × Config Y n) => (rules j).map q.1 q.2 :=
  (hr j).2.2.2.2.1

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] in
theorem measurable_stepDens_none (b : Bool) (j : J) :
    Measurable fun z : Config X n × Config Y n => stepDens (rules := rules) b ⟨j, none⟩ z := by
  cases b
  · exact (hr j).2.2.1.ennreal_ofReal
  · exact measurable_const

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] in
theorem measurable_stepDens_some (b : Bool) (j : J) :
    Measurable fun q : (rules j).Mark × (Config X n × Config Y n) =>
      stepDens (rules := rules) b ⟨j, some q.1⟩ q.2 := by
  cases b
  · exact ((hr j).2.2.2.1.comp measurable_swap).ennreal_ofReal
  · exact measurable_const

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] in
theorem measurable_runState {m : ℕ} (s : Fin m → J) :
    Measurable fun y : (Config X n × Config Y n) × ((i : Fin m) → Unit ⊕ (rules (s i)).Mark) =>
      runState y.1 (List.ofFn fun i => (⟨s i, (y.2 i).getRight?⟩ : Attempt rules)) := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, runState, List.foldl_nil]
    exact measurable_fst
  | succ m ih =>
    let H : (Unit ⊕ (rules (s 0)).Mark) ×
        ((Config X n × Config Y n) × ((i : Fin m) → Unit ⊕ (rules (s i.succ)).Mark)) →
          Config X n × Config Y n := fun q =>
      runState (attemptMap (⟨s 0, q.1.getRight?⟩ : Attempt rules) q.2.1)
        (List.ofFn fun i => (⟨s i.succ, (q.2.2 i).getRight?⟩ : Attempt rules))
    have hH : Measurable H := by
      apply measurable_sum_prod
      · exact (ih fun i => s i.succ).comp measurable_snd
      · exact (ih fun i => s i.succ).comp
          (((measurable_map_mark hr (s 0)).comp
              (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp measurable_snd))
    have ht : Measurable fun y : (Config X n × Config Y n) ×
        ((i : Fin (m + 1)) → Unit ⊕ (rules (s i)).Mark) =>
        (y.2 0, (y.1, fun i : Fin m => y.2 i.succ)) :=
      ((measurable_pi_apply 0).comp measurable_snd).prodMk (measurable_fst.prodMk
        (Measurable.of_eval fun i : Fin m => (measurable_pi_apply i.succ).comp measurable_snd))
    refine (congrArg Measurable (funext fun y => ?_)).mp (hH.comp ht)
    simp only [H, Function.comp, List.ofFn_succ, runState, List.foldl_cons]

omit [Fintype X] [Fintype Y] [Fintype J] in
theorem measurable_runDens (F : Finset (J × ℕ)) {m : ℕ} (s : Fin m → J) (c : J → ℕ) :
    Measurable fun y : (Config X n × Config Y n) × ((i : Fin m) → Unit ⊕ (rules (s i)).Mark) =>
      runDens F c y.1 (List.ofFn fun i => (⟨s i, (y.2 i).getRight?⟩ : Attempt rules)) := by
  induction m generalizing c with
  | zero =>
    simp only [List.ofFn_zero, runDens]
    exact measurable_const
  | succ m ih =>
    let c' := Function.update c (s 0) (c (s 0) + 1)
    let b := decide ((s 0, c (s 0) + 1) ∈ F)
    let H : (Unit ⊕ (rules (s 0)).Mark) ×
        ((Config X n × Config Y n) × ((i : Fin m) → Unit ⊕ (rules (s i.succ)).Mark)) →
          ℝ≥0∞ := fun q =>
      stepDens b (⟨s 0, q.1.getRight?⟩ : Attempt rules) q.2.1 *
        runDens F c' (attemptMap (⟨s 0, q.1.getRight?⟩ : Attempt rules) q.2.1)
          (List.ofFn fun i => (⟨s i.succ, (q.2.2 i).getRight?⟩ : Attempt rules))
    have hH : Measurable H := by
      apply measurable_sum_prod
      · exact ((measurable_stepDens_none hr b (s 0)).comp
            (measurable_fst.comp measurable_snd)).mul
          ((ih (fun i => s i.succ) c').comp measurable_snd)
      · have h₁ : Measurable fun q : (rules (s 0)).Mark × ((Config X n × Config Y n) ×
            ((i : Fin m) → Unit ⊕ (rules (s i.succ)).Mark)) => (q.1, q.2.1) :=
          measurable_fst.prodMk (measurable_fst.comp measurable_snd)
        exact ((measurable_stepDens_some hr b (s 0)).comp h₁).mul
          ((ih (fun i => s i.succ) c').comp (((measurable_map_mark hr (s 0)).comp h₁).prodMk
            (measurable_snd.comp measurable_snd)))
    have ht : Measurable fun y : (Config X n × Config Y n) ×
        ((i : Fin (m + 1)) → Unit ⊕ (rules (s i)).Mark) =>
        (y.2 0, (y.1, fun i : Fin m => y.2 i.succ)) :=
      ((measurable_pi_apply 0).comp measurable_snd).prodMk (measurable_fst.prodMk
        (Measurable.of_eval fun i : Fin m => (measurable_pi_apply i.succ).comp measurable_snd))
    refine (congrArg Measurable (funext fun y => ?_)).mp (hH.comp ht)
    simp only [H, b, c', Function.comp, List.ofFn_succ, runDens]

omit [Fintype X] [Fintype Y] in
theorem measurable_runW (F : Finset (J × ℕ)) (p : J → ℝ) {m : ℕ} (s : Fin m → J)
    (A : Finset J) (c : J → ℕ) :
    Measurable fun y : (Config X n × Config Y n) × ((i : Fin m) → Unit ⊕ (rules (s i)).Mark) =>
      runW F p A c y.1 (List.ofFn fun i => (⟨s i, (y.2 i).getRight?⟩ : Attempt rules)) := by
  classical
  induction m generalizing A c with
  | zero =>
    simp only [List.ofFn_zero, runW]
    exact measurable_const
  | succ m ih =>
    by_cases hA : Least p A (s 0)
    swap
    · simp only [List.ofFn_succ, runW, ite_eq_right hA]
      exact measurable_const
    let c' := Function.update c (s 0) (c (s 0) + 1)
    let b := decide ((s 0, c (s 0) + 1) ∈ F)
    let H : (Unit ⊕ (rules (s 0)).Mark) ×
        ((Config X n × Config Y n) × ((i : Fin m) → Unit ⊕ (rules (s i.succ)).Mark)) →
          ℝ≥0∞ := fun q =>
      stepDens b (⟨s 0, q.1.getRight?⟩ : Attempt rules) q.2.1 *
        runW F p (step A (⟨s 0, q.1.getRight?⟩ : Attempt rules)) c'
          (attemptMap (⟨s 0, q.1.getRight?⟩ : Attempt rules) q.2.1)
          (List.ofFn fun i => (⟨s i.succ, (q.2.2 i).getRight?⟩ : Attempt rules))
    have hH : Measurable H := by
      apply measurable_sum_prod
      · exact ((measurable_stepDens_none hr b (s 0)).comp
            (measurable_fst.comp measurable_snd)).mul
          ((ih (fun i => s i.succ) (A.erase (s 0)) c').comp measurable_snd)
      · have h₁ : Measurable fun q : (rules (s 0)).Mark × ((Config X n × Config Y n) ×
            ((i : Fin m) → Unit ⊕ (rules (s i.succ)).Mark)) => (q.1, q.2.1) :=
          measurable_fst.prodMk (measurable_fst.comp measurable_snd)
        exact ((measurable_stepDens_some hr b (s 0)).comp h₁).mul
          ((ih (fun i => s i.succ) (A ∪ neighbours rules (s 0)) c').comp
            (((measurable_map_mark hr (s 0)).comp h₁).prodMk
              (measurable_snd.comp measurable_snd)))
    have ht : Measurable fun y : (Config X n × Config Y n) ×
        ((i : Fin (m + 1)) → Unit ⊕ (rules (s i)).Mark) =>
        (y.2 0, (y.1, fun i : Fin m => y.2 i.succ)) :=
      ((measurable_pi_apply 0).comp measurable_snd).prodMk (measurable_fst.prodMk
        (Measurable.of_eval fun i : Fin m => (measurable_pi_apply i.succ).comp measurable_snd))
    refine (congrArg Measurable (funext fun y => ?_)).mp (hH.comp ht)
    simp only [H, b, c', Function.comp, List.ofFn_succ, runW, ite_eq_left hA]

end SigmaModel.HistoryRunLaw
