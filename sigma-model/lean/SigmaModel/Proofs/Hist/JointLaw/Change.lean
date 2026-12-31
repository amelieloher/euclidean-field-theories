module

public import SigmaModel.Proofs.Hist.JointLaw.Factor

/-!
# `HistoryJointLaw`, the change of variables along a run (P2:L1823–1845)

Undoing the moves of a list of attempts, the last one first, changes the area by the product
of the inverse area Jacobians at the post-test states.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.HistoryJointLaw

open SigmaModel.Hist SigmaModel.Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

/-- The product of the inverse area Jacobians along a list of attempts. -/
def jacList (d : StepData X Y (Site R R) J n) :
    List (Attempt d.rules) → State X Y n → ℝ
  | [], _ => 1
  | a :: L, r => jacFactor d a (undoList d L r) * jacList d L r

omit [DecidableEq X] [DecidableEq Y] in
lemma jacFactor_pos (hd : RuleProperties d C P c₀ cPath) (a : Attempt d.rules)
    (r : State X Y n) : 0 < jacFactor d a r := by
  obtain ⟨j, _ | mark⟩ := a
  · exact one_pos
  · exact ((hd.jacobian j mark).2.2 r).1

omit [DecidableEq X] [DecidableEq Y] in
lemma measurable_jacFactor (hd : RuleProperties d C P c₀ cPath) (a : Attempt d.rules) :
    Measurable (jacFactor d a) := by
  obtain ⟨j, _ | mark⟩ := a
  · exact measurable_const
  · exact (hd.jacobian j mark).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
lemma measurable_attemptMap (hr : ∀ j, (d.rules j).Normalized) (a : Attempt d.rules) :
    Measurable (attemptMap a) ∧ Measurable (attemptMap a).symm := by
  obtain ⟨j, _ | mark⟩ := a
  · exact ⟨measurable_id, measurable_id⟩
  · obtain ⟨-, hB, -, -, hm, hs, -⟩ := hr j
    exact ⟨hm.comp (measurable_prodMk_left (x := mark)),
      hs.comp (measurable_prodMk_left (x := mark))⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
lemma measurable_undoList (hr : ∀ j, (d.rules j).Normalized) (L : List (Attempt d.rules)) :
    Measurable (undoList d L) := by
  induction L with
  | nil => exact measurable_id
  | cons a L ih => exact (measurable_attemptMap hr a).2.comp ih

omit [DecidableEq X] [DecidableEq Y] in
lemma measurable_jacList (hd : RuleProperties d C P c₀ cPath) (L : List (Attempt d.rules)) :
    Measurable (jacList d L) := by
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    exact ((measurable_jacFactor hd a).comp (measurable_undoList hd.normalized L)).mul ih

omit [DecidableEq X] [DecidableEq Y] in
/-- The change of variables for one attempt. -/
lemma lintegral_area_attempt (hd : RuleProperties d C P c₀ cPath) (a : Attempt d.rules)
    {φ : State X Y n → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ w, φ w ∂d.area =
      ∫⁻ y, ENNReal.ofReal (jacFactor d a y) * φ ((attemptMap a).symm y) ∂d.area := by
  have hm := measurable_attemptMap hd.normalized a
  obtain ⟨j, _ | mark⟩ := a
  · refine lintegral_congr fun y => ?_
    change φ y = ENNReal.ofReal 1 * φ y
    rw [ENNReal.ofReal_one, one_mul]
  · obtain ⟨hJ, hmap, -⟩ := hd.jacobian j mark
    have h1 : ∫⁻ w, φ w ∂d.area =
        ∫⁻ y, φ (((d.rules j).map mark).symm y) ∂d.area.map ((d.rules j).map mark) := by
      have h := lintegral_map (μ := d.area) (hφ.comp hm.2) hm.1
      refine Eq.trans (lintegral_congr fun w => ?_) h.symm
      exact congrArg φ (Equiv.symm_apply_apply _ w).symm
    rw [h1, hmap]
    exact lintegral_withDensity_eq_lintegral_mul d.area hJ.ennreal_ofReal (hφ.comp hm.2)

omit [DecidableEq X] [DecidableEq Y] in
/-- The change of variables along a list of attempts. -/
lemma lintegral_area_undoList (hd : RuleProperties d C P c₀ cPath)
    (L : List (Attempt d.rules)) :
    ∀ φ : State X Y n → ℝ≥0∞, Measurable φ →
      ∫⁻ w, φ w ∂d.area =
        ∫⁻ r, ENNReal.ofReal (jacList d L r) * φ (undoList d L r) ∂d.area := by
  induction L with
  | nil =>
    intro φ _
    refine lintegral_congr fun r => ?_
    change φ r = ENNReal.ofReal 1 * φ r
    rw [ENNReal.ofReal_one, one_mul]
  | cons a L ih =>
    intro φ hφ
    have hm := measurable_attemptMap hd.normalized a
    rw [lintegral_area_attempt hd a hφ]
    have h := ih (fun y => ENNReal.ofReal (jacFactor d a y) * φ ((attemptMap a).symm y))
      ((measurable_jacFactor hd a).ennreal_ofReal.mul (hφ.comp hm.2))
    rw [h]
    refine lintegral_congr fun r => ?_
    change _ = ENNReal.ofReal (jacFactor d a (undoList d L r) * jacList d L r) *
      φ ((attemptMap a).symm (undoList d L r))
    rw [ENNReal.ofReal_mul (jacFactor_pos hd a _).le]
    ring

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
lemma jacList_ofFn {m : ℕ} (f : Fin m → Attempt d.rules) (r : State X Y n) :
    jacList d (List.ofFn f) r =
      ∏ i : Fin m, jacFactor d (f i) (undoList d ((List.ofFn f).drop (i.val + 1)) r) := by
  induction m with
  | zero => simp [jacList]
  | succ m ih =>
    rw [Fin.prod_univ_succ, List.ofFn_succ]
    change jacFactor d (f 0) (undoList d (List.ofFn fun i => f i.succ) r) *
      jacList d (List.ofFn fun i => f i.succ) r = _
    rw [ih fun i => f i.succ]
    rfl

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
/-- The Jacobian of a word is the product along its attempts. -/
lemma jacobian_eq_jacList (g : d.Word) (r : State X Y n) :
    d.jacobian g r = jacList d g.attempts r := by
  rw [jacobian_eq]
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) (jacList_ofFn g.attempt r).symm
  rw [preTest_eq]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- The change of variables of a word: from initial states to output states. -/
lemma lintegral_area_word (hd : RuleProperties d C P c₀ cPath) (g : d.Word)
    {φ : State X Y n → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ w, φ w ∂d.area =
      ∫⁻ r, ENNReal.ofReal (d.jacobian g r) * φ (g.undo r) ∂d.area := by
  rw [lintegral_area_undoList hd g.attempts φ hφ]
  refine lintegral_congr fun r => ?_
  rw [jacobian_eq_jacList, word_undo]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- At the output of a run, the forward density is the product of the attempt densities. -/
lemma forwardDensity_eq_prod (g : d.Word) (w : State X Y n) :
    d.forwardDensity ∅ w g =
      ∏ i : Fin g.1.2.1.val, d.attemptDensity g (runState w g.attempts) i := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [attemptDensity_eq, preTest_eq, ← runState_take]
  simp only [Finset.notMem_empty, ite_false]
  unfold density
  split <;> split <;> simp_all

end

end SigmaModel.HistoryJointLaw
