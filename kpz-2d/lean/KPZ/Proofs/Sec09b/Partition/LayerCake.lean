module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The integrated excess-height tail

The layer-cake calculation in Step 2 of the proof of Lemma 9.19.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Partition

/-- An exponential bound on the sum of tails controls the sum of means. -/
public theorem sum_integral_of_exp_tails {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) [SFinite μ] (f : ι → α → ℝ)
    (hf : ∀ j, Measurable (f j)) (hn : ∀ j x, 0 ≤ f j x)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (ht : ∀ t : ℝ, 0 ≤ t → (∑ j, μ {x | t < f j x}) ≤ ENNReal.ofReal (C * Real.exp (-(c * t)))) :
    (∀ j, Integrable (f j) μ) ∧ (∑ j, ∫ x, f j x ∂μ) ≤ C / c := by
  let M (j : ι) (t : ℝ) := μ {x | t < f j x}
  have hm (j : ι) : Measurable (M j) :=
    (show Antitone (M j) from fun a b hab => measure_mono fun x hx => hab.trans_lt hx).measurable
  have he : IntegrableOn (fun t : ℝ => C * Real.exp (-c * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).const_mul C
  have hlin : (∑ j, ∫⁻ x, ENNReal.ofReal (f j x) ∂μ) ≤ ENNReal.ofReal (C / c) := by
    conv_lhs =>
      congr
      · skip
      · ext j
        rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall (hn j)) (hf j).aemeasurable]
    change (∑ j, ∫⁻ t in Ioi (0 : ℝ), M j t) ≤ _
    rw [← lintegral_finsetSum _ (fun j _ => hm j)]
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-c * t)) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall fun t ht' => by simpa only [neg_mul] using ht t (le_of_lt ht')))
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal he
          (Eventually.of_forall fun t => mul_nonneg hC (Real.exp_pos _).le)]
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc) 0]
        simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, mul_one_div]
  have hfinite (j : ι) : (∫⁻ x, ENNReal.ofReal (f j x) ∂μ) < ∞ :=
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)).trans_lt
      (hlin.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨fun j => ⟨(hf j).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn j _)] using hfinite j
  · have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    rw [ENNReal.toReal_ofReal (div_nonneg hC hc.le), ENNReal.toReal_sum (fun j _ => (hfinite j).ne)] at hh
    simpa only [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hn _))
      (hf _).aestronglyMeasurable] using hh

/-- Exponentiating a nonnegative function with an exponential tail costs
`1 + C * a / (c - a)` when the tilt parameter is smaller than the tail rate. -/
public theorem lintegral_exp_of_exp_tail {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {C c a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hac : a < c)
    (ht : ∀ t : ℝ, 0 ≤ t → μ {x | t < f x} ≤ ENNReal.ofReal (C * Real.exp (-(c * t)))) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * f x)) ∂μ) ≤ ENNReal.ofReal (1 + C * a / (c - a)) := by
  let g (t : ℝ) := a * Real.exp (a * t)
  have hg : Continuous g := by fun_prop
  have he (t : ℝ) : (∫ u in 0..t, g u) = Real.exp (a * t) - 1 := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => Real.exp (a * u)) (f' := g) (a := 0) (b := t)
      (fun u _ => by simpa only [g, id_eq, mul_one, mul_comm (Real.exp (a * u)) a] using ((hasDerivAt_id u).const_mul a).exp)
      (hg.intervalIntegrable _ _)
    simpa only [mul_zero, Real.exp_zero] using H
  have hh := lintegral_comp_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hn) hf.aemeasurable
    (g := g) (fun _ _ => hg.intervalIntegrable _ _)
    (Eventually.of_forall fun _ => mul_nonneg ha.le (Real.exp_pos _).le)
  simp_rw [he] at hh
  have hf' (x : α) : ENNReal.ofReal (Real.exp (a * f x)) =
      1 + ENNReal.ofReal (Real.exp (a * f x) - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha.le (hn x))))]
    congr 1
    ring
  simp_rw [hf']
  rw [lintegral_add_left measurable_const, lintegral_one, measure_univ, hh]
  have hi : IntegrableOn (fun t : ℝ => (C * a) * Real.exp ((a - c) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (sub_neg.2 hac) 0).const_mul _
  calc
    _ ≤ 1 + ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((C * a) * Real.exp ((a - c) * t)) := by
      apply add_le_add_right
      apply lintegral_mono_ae
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht' => ?_)
      refine (mul_le_mul_of_nonneg_right (ht t ht'.le) zero_le).trans_eq ?_
      dsimp only [g]
      rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_pos _).le)]
      congr 1
      rw [sub_mul, sub_eq_add_neg, add_comm, Real.exp_add]
      ring
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun _ => mul_nonneg (mul_nonneg hC ha.le) (Real.exp_pos _).le),
        integral_const_mul, integral_exp_mul_Ioi (sub_neg.2 hac) 0]
      rw [show a - c = -(c - a) by ring]
      simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, mul_one_div]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]

end KPZ.Partition
