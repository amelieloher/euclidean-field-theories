module

public import KPZ.Statements.Sec05.Energy
public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Contraction
import KPZ.Proofs.Sec05.Energy.Heat
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Uniform comparison on the unit torus

The long smoothing times of Step 1 of the proof of Proposition 5.10 are handled by uniform
comparison of the heat averages on bounded nonnegative periodic tests.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Energy

open Foundations.HeightHeat

private theorem unit_integral_le {s : ℝ} (hs : 1 ≤ s) {h : Height} (hh : IsPeriodic 1 h)
    {f : Plane → ℝ} (hf : Measurable f) (hfper : IsPeriodic 1 f) {B : ℝ}
    (hf₀ : ∀ y, 0 ≤ f y) (hfB : ∀ y, f y ≤ B) :
    (∫ y, f y ∂maximiser s h 0) ≤
      heatRowConstant 1 ^ 2 * ∫ y, f y ∂maximiser 1 h 0 := by
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic one_pos ENNReal.one_lt_top (h := h) hh
  have hC' (y : Plane) := (le_abs_self (h y)).trans (hC y)
  let g (y : Plane) := Real.exp (h y)
  have hg : Measurable g := h.continuous.measurable.exp
  have hgp : IsPeriodic 1 g := fun a ha y => congrArg Real.exp (hh a ha y)
  have hgn (y : Plane) : 0 ≤ g y := (Real.exp_pos _).le
  have hgb (y : Plane) : |g y| ≤ Real.exp C := by
    rw [abs_of_nonneg (hgn y)]
    exact Real.exp_le_exp.mpr (hC' y)
  have hfgn (y : Plane) : 0 ≤ (f * g) y := mul_nonneg (hf₀ y) (hgn y)
  have hfgp : IsPeriodic 1 (f * g) := fun a ha y => by
    simp only [Pi.mul_apply, hfper a ha, hgp a ha]
  have hfgb (y : Plane) : |(f * g) y| ≤ B * Real.exp C := by
    simp only [Pi.mul_apply, abs_mul, abs_of_nonneg (hf₀ y)]
    exact mul_le_mul (hfB y) (hgb y) (abs_nonneg _) ((hf₀ y).trans (hfB y))
  have hnum := unit_heat_compare (hf.mul hg) hfgp hfgb hfgn hs 0 0
  have hden := unit_heat_compare_reverse hg hgp hgb hgn hs 0 0
  have hs₀ := zero_lt_one.trans_le hs
  have h₁ : 0 < heatAverage 1 g 0 := average_pos one_pos h.continuous.measurable hC' _
  have h₂ : 0 < heatAverage s g 0 := average_pos hs₀ h.continuous.measurable hC' _
  have h₁n : 0 ≤ heatAverage 1 (f * g) 0 :=
    (heatAverage_bounds one_pos (hf.mul hg) hfgn
      (fun z => (le_abs_self _).trans (hfgb z)) 0).1
  let D := heatRowConstant 1
  have hD : 0 < D := zero_lt_one.trans (heatRowConstant_gt_one 1)
  rw [maximiser_integral_eq hs₀ h.continuous.measurable 0 h₂,
    maximiser_integral_eq one_pos h.continuous.measurable 0 h₁]
  change heatAverage s (f * g) 0 / heatAverage s g 0 ≤ D ^ 2 *
    (heatAverage 1 (f * g) 0 / heatAverage 1 g 0)
  rw [← mul_div_assoc, le_div_iff₀ h₁, div_mul_eq_mul_div, div_le_iff₀ h₂]
  calc
    _ ≤ (D * heatAverage 1 (f * g) 0) * (D * heatAverage s g 0) :=
      mul_le_mul hnum hden h₁.le (mul_nonneg hD.le h₁n)
    _ = _ := by ring

/-- On the unit torus, the normalized tilted measures at every admissible time
give pair densities bounded by a fixed multiple of the pair density at time one. -/
public theorem unit_pairDensity_le (η : Mollifier) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    {s : ℝ} (hs : 1 ≤ s) {h : Height} (hh : IsPeriodic 1 h) :
    pairDensity η 1 r (maximiser s h 0) ≤
      heatRowConstant 1 ^ 4 * pairDensity η 1 r (maximiser 1 h 0) := by
  let f := periodize 1 (rescale r η.autocorr)
  let A := maximiser s h 0
  let M := maximiser 1 h 0
  let D := heatRowConstant 1 ^ 2
  let C := rescale r η.autocorr 0
  let _ : IsProbabilityMeasure A := by
    obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic one_pos ENNReal.one_lt_top (h :=
      h) hh
    exact maximiser_probability (zero_lt_one.trans_le hs) h.continuous.measurable
      (fun z => (le_abs_self _).trans (hB z)) _
  let _ : IsProbabilityMeasure M := by
    obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic one_pos ENNReal.one_lt_top (h :=
      h) hh
    exact maximiser_probability one_pos h.continuous.measurable
      (fun z => (le_abs_self _).trans (hB z)) _
  have hf : Continuous f := resolvent_continuous_periodize_autocorr η hr one_pos
  have hr' : ENNReal.ofReal r ≤ 1 := by exact_mod_cast ENNReal.ofReal_le_ofReal hr₁
  have hb (z : Plane) : 0 ≤ f z ∧ f z ≤ C :=
    resolvent_periodize_autocorr_bounds η hr one_pos hr' _
  have hper : IsPeriodic 1 f := fun a ha z => WeightAux.periodize_add_lattice _ _ _ ha
  have hp (y : Plane) : IsPeriodic 1 (fun z => f (y - z)) := by
    intro a ha z
    dsimp only
    rw [show y - (z + a) = (y - z) + (-a) by abel,
      hper _ (WeightAux.neg_mem_lattice ha)]
  let F (A' : Measure Plane) (y : Plane) := ∫ z, f (y - z) ∂A'
  have hm (A' : Measure Plane) [IsProbabilityMeasure A'] : Measurable (F A') :=
    ((hf.measurable.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := A')).measurable
  have hFper (A' : Measure Plane) : IsPeriodic 1 (F A') := by
    intro a ha y
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only
      rw [show y + a - z = (y - z) + a by abel, hper _ ha]
  have hF₀ (A' : Measure Plane) (y : Plane) : 0 ≤ F A' y :=
    integral_nonneg fun z => (hb (y - z)).1
  have hFb (A' : Measure Plane) [IsProbabilityMeasure A'] (y : Plane) : F A' y ≤ C := by
    have H := norm_integral_le_of_norm_le_const (μ := A') (f := fun z => f (y - z))
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb (y - z)).1]
        exact (hb (y - z)).2)
    simpa only [F, Real.norm_eq_abs, abs_of_nonneg (hF₀ A' y), probReal_univ, mul_one] using H
  have hFi (A' : Measure Plane) [IsProbabilityMeasure A'] : Integrable (F A') A :=
    Integrable.of_bound (hm A').aestronglyMeasurable C (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ A' y)]
      exact hFb A' y)
  have H (y : Plane) : F A y ≤ D * F M y :=
    unit_integral_le hs hh (hf.measurable.comp (measurable_const.sub measurable_id))
      (hp y) (fun z => (hb (y - z)).1) (fun z => (hb (y - z)).2)
  calc
    pairDensity η 1 r A ≤ ∫ y, D * F M y ∂A :=
      integral_mono (hFi A) ((hFi M).const_mul D) H
    _ = D * ∫ y, F M y ∂A := integral_const_mul _ _
    _ ≤ D * (D * ∫ y, F M y ∂M) := mul_le_mul_of_nonneg_left
      (unit_integral_le hs hh (hm M) (hFper M) (hF₀ M) (hFb M)) (sq_nonneg _)
    _ = _ := by change D * (D * pairDensity η 1 r M) = _; dsimp only [D]; ring

end KPZ.Energy
