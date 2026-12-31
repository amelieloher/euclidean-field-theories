module

public import SigmaModel.Proofs.Grad.InitialRemoval.Pointwise
public import SigmaModel.Proofs.Hist.PrefixPaths.Replay

/-!
# `GradInitialRemoval`, the integral of the removal sum over the runs (l.grad.initial, Step 2)

Target: P2:L3640–3650. The integral of the removal sum at the end of a run, with any imposed
successes, is bounded by the costs of the changes along single failures (Step 1, P2:L3626–3638),
summed over the attempt number with the weights `2^t` and over the labels with bounded overlap.
-/

public section

namespace SigmaModel.GradInitialRemoval

open Compact Hist Grad MeasureTheory
open scoped ENNReal

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {h : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

/-- The sum over the attempt number (P2:L3650): at most four when the decay beats `2^t`. -/
theorem sum_two_pow_mul_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) (N : ℕ) :
    ∑ s ∈ Finset.range N, 2 ^ (s + 1) * q ^ s ≤ 4 := by
  have h1 : ∑ s ∈ Finset.range N, 2 ^ (s + 1) * q ^ s ≤
      ∑ s ∈ Finset.range N, 2 * (1 / 2 : ℝ) ^ s := by
    refine Finset.sum_le_sum fun s _ => ?_
    rw [pow_succ', mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) s) zero_le_two
  rw [← Finset.mul_sum] at h1
  have := sum_geometric_two_le N
  linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- P2:L3644, L3650: the weighted sum over the labels, using the bounded overlap. -/
theorem sum_labelWeight_le (hr : RuleProperties h C P c₀ cPath) {u : ℝ} (hu : 0 ≤ u)
    (y : Site R R) (τ : X → ℝ) (hτ : ∀ x, 0 ≤ τ x) :
    ∑ j : J, labelWeight h u y j *
        (∑ x : X, if h.block x ∈ (h.rules j).moving then τ x else 0) ≤
      C * ∑ x : X, Real.exp (-u * siteDist y (h.block x)) * τ x := by
  classical
  have hpoint (j : J) : labelWeight h u y j *
        (∑ x : X, if h.block x ∈ (h.rules j).moving then τ x else 0) ≤
      ∑ x : X, if h.block x ∈ (h.rules j).moving then
        Real.exp (-u * siteDist y (h.block x)) * τ x else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hτ x)
      refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hu)
      exact_mod_cast Finset.le_sup (f := siteDist y) hx
    · rw [mul_zero]
  refine (Finset.sum_le_sum fun j _ => hpoint j).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hr.overlap (h.block x))
    (mul_nonneg (Real.exp_pos _).le (hτ x))

omit [DecidableEq X] [DecidableEq Y] in
/-- The integral of the removal sum over the runs, from the costs of single failures. -/
theorem lintegral_removalTerm_le (hr : RuleProperties h C P c₀ cPath) {o : PrefixOrder h}
    (hgood : PrefixOrder.Good h o)
    (hOcc : ∀ t j, MeasurableSet {z : State X Y n × h.Word | o.occurs h t j z.2})
    (hPair : ∀ t j, Measurable (o.pair h t j))
    (f : Config X n → ℂ) (hf : Measurable f) {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M)
    {u : ℝ} (hu : 0 ≤ u) (y : Site R R) (F : Finset (J × ℕ))
    [IsFiniteMeasure (h.runLaw F)]
    {K c : ℝ} (hK : 0 ≤ K) (hq : Real.exp (-c * h.b) ≤ 1 / 4)
    (τ : X → ℝ) (hτ : ∀ x, 0 ≤ τ x)
    (hcost : ∀ (t : ℕ), 1 ≤ t → ∀ j,
      (∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂o.pairLaw h F t j) ≤
        K * Real.exp (-c * h.b * (t - 1 : ℕ)) *
          ∑ x : X, if h.block x ∈ (h.rules j).moving then τ x else 0) :
    (∫⁻ z, ENNReal.ofReal (removalTerm h u y f (z.2.finish z.1)) ∂h.runLaw F) ≤
      ENNReal.ofReal (4 * K * C * ∑ x : X, Real.exp (-u * siteDist y (h.block x)) * τ x) := by
  classical
  set q := Real.exp (-c * h.b) with hqdef
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  set Sm : J → ℝ := fun j => ∑ x : X, if h.block x ∈ (h.rules j).moving then τ x else 0 with hSm
  have hSm0 (j : J) : 0 ≤ Sm j := Finset.sum_nonneg fun x _ => by
    split
    · exact hτ x
    · exact le_rfl
  set w : ℕ → J → ℝ := fun s j => 2 ^ (s + 1) * labelWeight h u y j with hw
  have hw0 (s : ℕ) (j : J) : 0 ≤ w s j := mul_nonneg (by positivity) (Real.exp_pos _).le
  have hpm (t : ℕ) (j : J) : Measurable (prefCost h o f t j) := by
    unfold prefCost
    exact Measurable.ite (hOcc t j)
      (((hf.comp (measurable_fst.comp (hPair t j))).sub
        (hf.comp (measurable_snd.comp (hPair t j)))).norm.pow_const 2) measurable_const
  -- one failure of a prefix
  have hone (s : ℕ) (j : J) :
      (∫⁻ z, ENNReal.ofReal (prefCost h o f (s + 1) j z) ∂h.runLaw F) ≤
        ENNReal.ofReal (K * q ^ s * Sm j) := by
    have hg : Measurable fun p : Config X n × Config X n => ‖f p.1 - f p.2‖ ^ 2 :=
      ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).norm.pow_const 2
    have he : (∫⁻ z, ENNReal.ofReal (prefCost h o f (s + 1) j z) ∂h.runLaw F) =
        ∫⁻ p, ENNReal.ofReal (‖f p.1 - f p.2‖ ^ 2) ∂o.pairLaw h F (s + 1) j := by
      unfold PrefixOrder.pairLaw
      rw [lintegral_map hg.ennreal_ofReal (hPair _ _), ← lintegral_indicator (hOcc _ _)]
      refine lintegral_congr fun z => ?_
      unfold prefCost
      by_cases hz : o.occurs h (s + 1) j z.2
      · rw [ite_eq_left hz, Set.indicator_of_mem (show z ∈ {z | o.occurs h (s + 1) j z.2} from hz)]
      · rw [ite_eq_right hz,
          Set.indicator_of_notMem (show z ∉ {z | o.occurs h (s + 1) j z.2} from hz),
          ENNReal.ofReal_zero]
    have hfin : IsFiniteMeasure (o.pairLaw h F (s + 1) j) := by
      unfold PrefixOrder.pairLaw
      infer_instance
    have hi : Integrable (fun p : Config X n × Config X n => ‖f p.1 - f p.2‖ ^ 2)
        (o.pairLaw h F (s + 1) j) := by
      refine Integrable.of_bound hg.aestronglyMeasurable ((M + M) ^ 2)
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _))) 2
    rw [he, ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((hcost (s + 1) (Nat.succ_pos _) j).trans_eq ?_)
    rw [Nat.add_sub_cancel, hqdef, ← Real.exp_nat_mul, mul_comm (s : ℝ)]
  -- the removal sum along a complete run
  have hpoint : ∀ᵐ z ∂h.runLaw F, ENNReal.ofReal (removalTerm h u y f (z.2.finish z.1)) ≤
      ∑ s ∈ Finset.range h.budget, ∑ j : J,
        ENNReal.ofReal (w s j) * ENNReal.ofReal (prefCost h o f (s + 1) j z) := by
    filter_upwards [HistoryPrefixPaths.ae_positive_run hr F] with z hz
    obtain ⟨-, hv, huniv, -⟩ := hz
    refine (ENNReal.ofReal_le_ofReal (removalTerm_finish_le h hr.locality hgood hv huniv hu y f
      z.1)).trans_eq ?_
    have hn (s : ℕ) (j : J) : 0 ≤ w s j * prefCost h o f (s + 1) j z :=
      mul_nonneg (hw0 _ _) (prefCost_nonneg _ _ _ _ _ _)
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => Finset.sum_nonneg fun j _ => hn s j]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hn s j]
    exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (hw0 _ _)
  have hsum : (∫⁻ z, ∑ s ∈ Finset.range h.budget, ∑ j : J,
        ENNReal.ofReal (w s j) * ENNReal.ofReal (prefCost h o f (s + 1) j z) ∂h.runLaw F) ≤
      ∑ s ∈ Finset.range h.budget, ∑ j : J, ENNReal.ofReal (w s j * (K * q ^ s * Sm j)) := by
    rw [lintegral_finsetSum _ fun s _ => Finset.measurable_fun_sum _ fun j _ =>
      ((hpm _ j).ennreal_ofReal).const_mul _]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [lintegral_finsetSum _ fun j _ => ((hpm _ j).ennreal_ofReal).const_mul _]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [lintegral_const_mul _ (hpm _ j).ennreal_ofReal, ENNReal.ofReal_mul (hw0 _ _)]
    exact mul_le_mul_right (hone s j) _
  refine (lintegral_mono_ae hpoint).trans (hsum.trans ?_)
  have hn (s : ℕ) (j : J) : 0 ≤ w s j * (K * q ^ s * Sm j) :=
    mul_nonneg (hw0 _ _) (mul_nonneg (mul_nonneg hK (pow_nonneg hq0 _)) (hSm0 _))
  simp_rw [← ENNReal.ofReal_sum_of_nonneg fun j (_ : j ∈ Finset.univ) => hn _ j]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => Finset.sum_nonneg fun j _ => hn s j]
  refine ENNReal.ofReal_le_ofReal ?_
  have hfac : (∑ s ∈ Finset.range h.budget, ∑ j : J, w s j * (K * q ^ s * Sm j)) =
      K * (∑ s ∈ Finset.range h.budget, 2 ^ (s + 1) * q ^ s) *
        ∑ j : J, labelWeight h u y j * Sm j := by
    rw [Finset.mul_sum (s := Finset.range h.budget), Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw]
    ring
  rw [hfac]
  have htime := sum_two_pow_mul_le hq0 hq h.budget
  have hlab := sum_labelWeight_le hr hu y τ hτ
  have h0 : 0 ≤ ∑ j : J, labelWeight h u y j * Sm j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (hSm0 j)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left htime hK) hlab h0
    (mul_nonneg hK (by norm_num))).trans_eq ?_
  ring

end SigmaModel.GradInitialRemoval
