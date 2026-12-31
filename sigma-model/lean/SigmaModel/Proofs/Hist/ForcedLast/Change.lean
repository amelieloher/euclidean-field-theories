module

public import SigmaModel.Proofs.Hist.ForcedLast.Weight
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Changing variables along a word, for `HistoryForcedLast.Stmt`
(P2:L1787–1800, L1883–1890).

Pushing the area through a word of attempts has the Jacobian of the word as
density, and every factor of a word is measurable in the marks and the state.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryForcedLast

noncomputable section

set_option linter.unusedSectionVars false

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}
  {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
  {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability passes to a pointwise equal function. -/
theorem measurable_of_pointwise {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} (h : Measurable f) (e : ∀ x, f x = g x) : Measurable g :=
  funext e ▸ h

/-- A measurable choice between the two kinds of attempt. -/
theorem measurable_optionMark {M Z W : Type*} [MeasurableSpace M] [MeasurableSpace Z]
    [MeasurableSpace W] {m : Ω → Unit ⊕ M} {s : Ω → Z} (hm : Measurable m)
    (hs : Measurable s) (F : Option M → Z → W) (h0 : Measurable (F none))
    (h1 : Measurable fun z : M × Z => F (some z.1) z.2) :
    Measurable fun ω => F (m ω).getRight? (s ω) := by
  have h : Measurable fun z : (Unit ⊕ M) × Z => F z.1.getRight? z.2 := by
    have h' : Measurable fun z : (Unit × Z) ⊕ (M × Z) =>
        Sum.elim (fun u : Unit × Z => F none u.2) (fun v : M × Z => F (some v.1) v.2) z :=
      Measurable.sumElim (h0.comp measurable_snd) h1
    refine measurable_of_pointwise
      (h'.comp (MeasurableEquiv.sumProdDistrib Unit M Z).measurable) fun z => ?_
    rcases z with ⟨u | v, z⟩ <;> rfl
  exact h.comp (hm.prodMk hs)

section Properties

variable (hP : RuleProperties d C P c₀ cPath)

include hP

theorem measurable_attempt_symm {j : J} {m : Ω → Unit ⊕ (d.rules j).Mark}
    {s : Ω → State X Y n} (hm : Measurable m) (hs : Measurable s) :
    Measurable fun ω => (attemptMap (⟨j, (m ω).getRight?⟩ : Attempt d.rules)).symm (s ω) := by
  refine measurable_optionMark hm hs
    (fun o z => (attemptMap (⟨j, o⟩ : Attempt d.rules)).symm z) measurable_id ?_
  exact (hP.normalized j).2.2.2.2.2.1

theorem measurable_densOf {j : J} {m : Ω → Unit ⊕ (d.rules j).Mark}
    {s : Ω → State X Y n} (hm : Measurable m) (hs : Measurable s) :
    Measurable fun ω => densOf (⟨j, (m ω).getRight?⟩ : Attempt d.rules) (s ω) := by
  refine measurable_optionMark hm hs
    (fun o z => densOf (⟨j, o⟩ : Attempt d.rules) z) (hP.normalized j).2.2.1 ?_
  exact (hP.normalized j).2.2.2.1.comp (measurable_snd.prodMk measurable_fst)

theorem measurable_jacOf (hS : RuleSmooth d C P) {j : J} {m : Ω → Unit ⊕ (d.rules j).Mark}
    {s : Ω → State X Y n} (hm : Measurable m) (hs : Measurable s) :
    Measurable fun ω => jacOf (⟨j, (m ω).getRight?⟩ : Attempt d.rules) (s ω) := by
  exact measurable_optionMark hm hs
    (fun o z => jacOf (⟨j, o⟩ : Attempt d.rules) z) measurable_const (hS.jacMeasurable j)

/-! ### Words whose marks depend on a parameter -/

/-- A list of letters with fixed labels and measurable marks. -/
def MeasurableWord {m : ℕ} (w : Ω → Fin m → Attempt d.rules) (lab : Fin m → J) : Prop :=
  ∀ i, ∃ q : Ω → Unit ⊕ (d.rules (lab i)).Mark, Measurable q ∧
    ∀ ω, w ω i = ⟨lab i, (q ω).getRight?⟩

theorem measurable_undoL {m : ℕ} {w : Ω → Fin m → Attempt d.rules} {lab : Fin m → J}
    (hw : MeasurableWord w lab) {s : Ω → State X Y n} (hs : Measurable s) :
    Measurable fun ω => undoL (List.ofFn (w ω)) (s ω) := by
  induction m with
  | zero => simpa [undoL] using hs
  | succ m ih =>
    obtain ⟨q, hq, e⟩ := hw 0
    have h := ih (w := fun ω i => w ω i.succ) (lab := fun i => lab i.succ) fun i => hw i.succ
    refine measurable_of_pointwise (measurable_attempt_symm hP hq h) fun ω => ?_
    rw [List.ofFn_succ, undoL_cons, e]

theorem measurable_suffixProd (T : Attempt d.rules → List (Attempt d.rules) → State X Y n → ℝ)
    (hT : ∀ {m : ℕ} {w : Ω → Fin (m + 1) → Attempt d.rules} {lab : Fin (m + 1) → J},
      MeasurableWord w lab → ∀ {s : Ω → State X Y n}, Measurable s → Measurable fun ω =>
        T (w ω 0) (List.ofFn fun i => w ω i.succ) (s ω))
    {m : ℕ} {w : Ω → Fin m → Attempt d.rules} {lab : Fin m → J}
    (hw : MeasurableWord w lab) {s : Ω → State X Y n} (hs : Measurable s) :
    Measurable fun ω => suffixProd (fun a u => T a u (s ω)) (List.ofFn (w ω)) := by
  induction m with
  | zero => simp [suffixProd]
  | succ m ih =>
    have h := ih (w := fun ω i => w ω i.succ) (lab := fun i => lab i.succ) fun i => hw i.succ
    refine measurable_of_pointwise ((hT hw hs).mul h) fun ω => ?_
    rw [List.ofFn_succ]
    rfl

theorem measurable_jacL (hS : RuleSmooth d C P) {m : ℕ} {w : Ω → Fin m → Attempt d.rules}
    {lab : Fin m → J} (hw : MeasurableWord w lab) {s : Ω → State X Y n} (hs : Measurable s) :
    Measurable fun ω => jacL (List.ofFn (w ω)) (s ω) := by
  refine measurable_suffixProd hP (fun a u r => jacOf a (undoL u r)) ?_ hw hs
  intro m w lab hw s hs
  obtain ⟨q, hq, e⟩ := hw 0
  have h := measurable_undoL hP (w := fun ω i => w ω i.succ) (lab := fun i => lab i.succ)
    (fun i => hw i.succ) hs
  refine measurable_of_pointwise (measurable_jacOf hP hS hq h) fun ω => ?_
  rw [e]

theorem measurable_bareL {m : ℕ} {w : Ω → Fin m → Attempt d.rules}
    {lab : Fin m → J} (hw : MeasurableWord w lab) {s : Ω → State X Y n} (hs : Measurable s) :
    Measurable fun ω => bareL (List.ofFn (w ω)) (s ω) := by
  refine measurable_suffixProd hP
    (fun a u r => if a.1 ∈ u.map Sigma.fst then densOf a (undoL (a :: u) r) else 1) ?_ hw hs
  intro m w lab hw s hs
  obtain ⟨q, hq, e⟩ := hw 0
  have h := measurable_undoL hP hw hs
  have hlab : ∀ ω, (List.ofFn fun i : Fin m => w ω i.succ).map Sigma.fst =
      List.ofFn fun i : Fin m => lab i.succ := by
    intro ω
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    obtain ⟨_, _, e'⟩ := hw i.succ
    exact congrArg Sigma.fst (e' ω)
  have h0 : ∀ ω, (w ω 0).1 = lab 0 := fun ω => congrArg Sigma.fst (e ω)
  by_cases hm : lab 0 ∈ List.ofFn fun i : Fin m => lab i.succ
  · refine measurable_of_pointwise (measurable_densOf hP hq h) fun ω => ?_
    rw [ite_eq_left (by rw [hlab, h0]; exact hm), List.ofFn_succ (f := w ω), e]
  · have h1 : ∀ ω, ¬ (w ω 0).1 ∈ (List.ofFn fun i : Fin m => w ω i.succ).map Sigma.fst := by
      intro ω
      rw [hlab, h0]
      exact hm
    simp only [ite_eq_right (h1 _)]
    exact measurable_const

/-! ### The change of variables -/

theorem lintegral_attempt_symm (a : Attempt d.rules)
    (f : State X Y n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r, f (attemptMap a r) ∂d.area) = ∫⁻ r, f r * ENNReal.ofReal (jacOf a r) ∂d.area := by
  obtain ⟨j, o⟩ := a
  cases o with
  | none => simp [attemptMap, jacOf]
  | some mark =>
    have hmap : Measurable ((d.rules j).map mark) :=
      (hP.normalized j).2.2.2.2.1.comp measurable_prodMk_left
    obtain ⟨hj, he, _⟩ := hP.jacobian j mark
    change (∫⁻ r, f ((d.rules j).map mark r) ∂d.area) =
      ∫⁻ r, f r * ENNReal.ofReal (d.invJac j mark r) ∂d.area
    rw [← lintegral_map hf hmap, he,
      lintegral_withDensity_eq_lintegral_mul _ hj.ennreal_ofReal hf]
    exact lintegral_congr fun r => mul_comm _ _

theorem measurable_undoL_const (w : List (Attempt d.rules)) :
    Measurable fun r : State X Y n => undoL w r := by
  induction w with
  | nil => exact measurable_id
  | cons a w ih =>
    have h : Measurable fun r => (attemptMap a).symm r := by
      obtain ⟨j, o⟩ := a
      cases o with
      | none => exact measurable_id
      | some mark => exact (hP.normalized j).2.2.2.2.2.1.comp measurable_prodMk_left
    simp only [undoL_cons]
    exact h.comp ih

theorem measurable_runState_const (w : List (Attempt d.rules)) :
    Measurable fun r : State X Y n => runState r w := by
  induction w with
  | nil => exact measurable_id
  | cons a w ih =>
    have h : Measurable fun r => attemptMap a r := by
      obtain ⟨j, o⟩ := a
      cases o with
      | none => exact measurable_id
      | some mark => exact (hP.normalized j).2.2.2.2.1.comp measurable_prodMk_left
    simp only [runState_cons]
    exact ih.comp h

theorem measurable_jacL_const (w : List (Attempt d.rules)) :
    Measurable fun r : State X Y n => jacL w r := by
  induction w with
  | nil => exact measurable_const
  | cons a w ih =>
    have h : Measurable fun r => jacOf a r := by
      obtain ⟨j, o⟩ := a
      cases o with
      | none => exact measurable_const
      | some mark => exact (hP.jacobian j mark).1
    exact (h.comp (measurable_undoL_const hP w)).mul ih

/-- The change of variables from the initial to the final state of a word. -/
theorem lintegral_runState (w : List (Attempt d.rules))
    (f : State X Y n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r, f (runState r w) ∂d.area) = ∫⁻ r, f r * ENNReal.ofReal (jacL w r) ∂d.area := by
  induction w generalizing f with
  | nil => simp [runState, jacL, suffixProd]
  | cons a w ih =>
    have hF : Measurable fun s => f (runState s w) := hf.comp (measurable_runState_const hP w)
    simp only [runState_cons]
    rw [lintegral_attempt_symm hP a _ hF]
    have hj : Measurable fun r : State X Y n => jacOf a r := by
      obtain ⟨j, o⟩ := a
      cases o with
      | none => exact measurable_const
      | some mark => exact (hP.jacobian j mark).1
    have h : ∀ r : State X Y n, f (runState r w) * ENNReal.ofReal (jacOf a r) =
        (fun s => f s * ENNReal.ofReal (jacOf a (undoL w s))) (runState r w) := by
      intro r
      simp only [undoL_runState]
    rw [lintegral_congr h, ih (fun s => f s * ENNReal.ofReal (jacOf a (undoL w s)))
      (hf.mul (hj.comp (measurable_undoL_const hP w)).ennreal_ofReal)]
    refine lintegral_congr fun r => ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul]
    · rfl
    unfold jacOf
    split
    · exact zero_le_one
    · exact ((hP.jacobian _ _).2.2 _).1.le

end Properties

end

end SigmaModel.HistoryForcedLast
