module

public import SigmaModel.Defs.Del.Removal
public import SigmaModel.Proofs.Grad.InitialRemoval.Proof

/-!
# `DelStepRemovalSum`: the removal sum over the runs (P2:L3721–3723)

Cauchy–Schwarz with the weights `2^t` (`GradInitialRemoval.removalTerm_finish_le`), the decay
`exp (-c b (t-1))` of the increments and `∑ 2^t exp (-c b (t-1)) ≤ 4` bound the integral of the
removal sum over the runs, with any imposed successes, by the majorants of the increments with the
spatial weights of their labels.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad
open scoped ENNReal

namespace SigmaModel.DelStepRemovalSum

/-- The real integral of a nonnegative function is at most its extended integral, also when the
function is not integrable. -/
theorem ofReal_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi (.of_forall hf)).le
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {h : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

/-- The removal form is at most the history average of the removal sum. -/
theorem ofReal_historyRemoval_le (u : ℝ) (y : Site R R) (f : Config X n → ℂ)
    (r : State X Y n) :
    ENNReal.ofReal (historyRemoval h u (some y) f r) ≤
      ∫⁻ γ, ENNReal.ofReal (GradInitialRemoval.removalTerm h u y f (r, γ)) ∂h.π ∅ r := by
  rw [GradInitialRemoval.historyRemoval_eq]
  exact ofReal_integral_le _ fun _ => GradInitialRemoval.removalTerm_nonneg _ _ _ _ _

omit [DecidableEq X] [DecidableEq Y] in
/-- The integral of the removal sum at the end of a run, with any imposed successes
(P2:L3721–3723). -/
theorem lintegral_runs_le (hr : RuleProperties h C P c₀ cPath) {o : PrefixOrder h}
    (ho : Del.IsPrefixOrder h o) {f : Config X n → ℂ} (hf : Measurable f) {c : ℝ}
    {M : J → ℝ≥0∞} (hM : Del.IncrementBound h o f c h.b M) (hq : Real.exp (-c * h.b) ≤ 1 / 4)
    (u : ℝ) (hu : 0 ≤ u) (y : Site R R) (F : Finset (J × ℕ)) :
    (∫⁻ z, ENNReal.ofReal (GradInitialRemoval.removalTerm h u y f (z.2.finish z.1))
        ∂h.runLaw F) ≤
      ∑ j, ENNReal.ofReal (4 * GradInitialRemoval.labelWeight h u y j) * M j := by
  classical
  obtain ⟨hgood, hOcc, hPair, -⟩ := ho
  set q := Real.exp (-c * h.b) with hqdef
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  set w : ℕ → J → ℝ := fun s j => 2 ^ (s + 1) * GradInitialRemoval.labelWeight h u y j with hw
  have hw0 (s : ℕ) (j : J) : 0 ≤ w s j := mul_nonneg (by positivity) (Real.exp_pos _).le
  have hpm (t : ℕ) (j : J) : Measurable (GradInitialRemoval.prefCost h o f t j) := by
    unfold GradInitialRemoval.prefCost
    exact Measurable.ite (hOcc t j)
      (((hf.comp (measurable_fst.comp (hPair t j))).sub
        (hf.comp (measurable_snd.comp (hPair t j)))).norm.pow_const 2) measurable_const
  -- one failure of a prefix
  have hone (s : ℕ) (j : J) :
      (∫⁻ z, ENNReal.ofReal (GradInitialRemoval.prefCost h o f (s + 1) j z) ∂h.runLaw F) ≤
        ENNReal.ofReal (q ^ s) * M j := by
    have hg : Measurable fun p : Config X n × Config X n =>
        ENNReal.ofReal (‖f p.1 - f p.2‖ ^ 2) :=
      (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
    have he : (∫⁻ z, ENNReal.ofReal (GradInitialRemoval.prefCost h o f (s + 1) j z)
          ∂h.runLaw F) =
        ∫⁻ p, ENNReal.ofReal (‖f p.1 - f p.2‖ ^ 2) ∂o.pairLaw h F (s + 1) j := by
      unfold PrefixOrder.pairLaw
      rw [lintegral_map hg (hPair _ _), ← lintegral_indicator (hOcc _ _)]
      refine lintegral_congr fun z => ?_
      unfold GradInitialRemoval.prefCost
      by_cases hz : o.occurs h (s + 1) j z.2
      · rw [ite_eq_left hz, Set.indicator_of_mem (show z ∈ {z | o.occurs h (s + 1) j z.2} from hz)]
      · rw [ite_eq_right hz,
          Set.indicator_of_notMem (show z ∉ {z | o.occurs h (s + 1) j z.2} from hz),
          ENNReal.ofReal_zero]
    rw [he]
    refine (hM F (s + 1) (Nat.succ_pos _) j).trans_eq ?_
    rw [Nat.add_sub_cancel, hqdef, ← Real.exp_nat_mul, mul_comm (s : ℝ)]
  -- the removal sum along a complete run
  have hpoint : ∀ᵐ z ∂h.runLaw F,
      ENNReal.ofReal (GradInitialRemoval.removalTerm h u y f (z.2.finish z.1)) ≤
      ∑ s ∈ Finset.range h.budget, ∑ j : J, ENNReal.ofReal (w s j) *
        ENNReal.ofReal (GradInitialRemoval.prefCost h o f (s + 1) j z) := by
    filter_upwards [HistoryPrefixPaths.ae_positive_run hr F] with z hz
    obtain ⟨-, hv, huniv, -⟩ := hz
    refine (ENNReal.ofReal_le_ofReal (GradInitialRemoval.removalTerm_finish_le h hr.locality
      hgood hv huniv hu y f z.1)).trans_eq ?_
    have hn (s : ℕ) (j : J) : 0 ≤ w s j * GradInitialRemoval.prefCost h o f (s + 1) j z :=
      mul_nonneg (hw0 _ _) (GradInitialRemoval.prefCost_nonneg _ _ _ _ _ _)
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => Finset.sum_nonneg fun j _ => hn s j]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hn s j]
    exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (hw0 _ _)
  refine (lintegral_mono_ae hpoint).trans ?_
  have hsum : (∫⁻ z, ∑ s ∈ Finset.range h.budget, ∑ j : J, ENNReal.ofReal (w s j) *
        ENNReal.ofReal (GradInitialRemoval.prefCost h o f (s + 1) j z) ∂h.runLaw F) ≤
      ∑ s ∈ Finset.range h.budget, ∑ j : J, ENNReal.ofReal (w s j * q ^ s) * M j := by
    rw [lintegral_finsetSum _ fun s _ => Finset.measurable_fun_sum _ fun j _ =>
      ((hpm _ j).ennreal_ofReal).const_mul _]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [lintegral_finsetSum _ fun j _ => ((hpm _ j).ennreal_ofReal).const_mul _]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [lintegral_const_mul _ (hpm _ j).ennreal_ofReal, ENNReal.ofReal_mul (hw0 _ _), mul_assoc]
    exact mul_le_mul_right (hone s j) _
  refine hsum.trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun s _ =>
    mul_nonneg (hw0 s j) (pow_nonneg hq0 s)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have htime := GradInitialRemoval.sum_two_pow_mul_le hq0 hq h.budget
  have hfac : ∑ s ∈ Finset.range h.budget, w s j * q ^ s =
      (∑ s ∈ Finset.range h.budget, 2 ^ (s + 1) * q ^ s) *
        GradInitialRemoval.labelWeight h u y j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hw]
    ring
  rw [hfac]
  exact mul_le_mul_of_nonneg_right htime (Real.exp_pos _).le

end SigmaModel.DelStepRemovalSum
