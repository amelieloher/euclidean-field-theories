module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Covariance

/-!
# Bounds and measurability for moments

These facts control moments on product probability spaces and show how
covariance behaves under measurable parameters and almost-everywhere equality.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace KPZ

/-- The integral of the pth power of the norm is the pth power of the Lp norm. -/
theorem lintegral_norm_pow_eq_eLpNorm {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℝ} (hf : AEStronglyMeasurable f μ) {p : ℕ} (hp : p ≠ 0) :
    (∫⁻ a, ENNReal.ofReal (‖f a‖ ^ p) ∂μ) = eLpNorm f p μ ^ p := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (p : ℝ≥0))
    (by exact_mod_cast hp) hf
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using he.symm

/-- Uniform moment bounds on sections give a bound on the product space. -/
theorem product_moment_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {P : Measure B} [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    {f : A × B → ℝ} (hf : Measurable f) {p : ℕ} (hp : p ≠ 0) {U : ℝ}
    (h : ∀ᵐ a ∂ν, eLpNorm (fun b => f (a, b)) p P ≤ ENNReal.ofReal U) :
    eLpNorm f p (ν.prod P) ≤ ENNReal.ofReal U := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  apply (ENNReal.rpow_le_rpow_iff hpR).mp
  simp only [ENNReal.rpow_natCast]
  rw [← lintegral_norm_pow_eq_eLpNorm hf.aestronglyMeasurable hp]
  rw [lintegral_prod _ ((hf.norm.pow_const p).ennreal_ofReal).aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal U ^ p) ?_).trans_eq (by simp)
  filter_upwards [h] with a ha
  have hm : AEStronglyMeasurable (fun b => f (a, b)) P :=
    (hf.comp (measurable_const.prodMk measurable_id : Measurable (Prod.mk a))).aestronglyMeasurable
  rw [lintegral_norm_pow_eq_eLpNorm (f := fun b => f (a, b)) hm hp]
  gcongr

/-- The absolute logarithm is bounded by the value plus its reciprocal. -/
theorem abs_log_le_add_inv {u : ℝ} (hu : 0 < u) : |Real.log u| ≤ u + u⁻¹ := by
  apply abs_le.mpr
  have h₁ := Real.log_le_sub_one_of_pos hu
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at h₂
  have hi := inv_nonneg.mpr hu.le
  constructor <;> linarith

/-- A probability average preserves an absolute bound. -/
theorem abs_integral_le_const {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] {f : X → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂m| ≤ M := by
  have hb : ∀ᵐ x ∂m, ‖f x‖ ≤ M := ae_of_all _ fun x => by
    simpa only [Real.norm_eq_abs] using hf x
  simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
    using norm_integral_le_of_norm_le_const hb

/-- Covariance depends only on the two almost-everywhere classes. -/
theorem covariance_congr_ae {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y X' Y' : Ω → ℝ}
    (hx : X =ᵐ[P] X') (hy : Y =ᵐ[P] Y') :
    cov[X, Y; P] = cov[X', Y'; P] := by
  unfold covariance
  rw [integral_congr_ae hx, integral_congr_ae hy]
  apply integral_congr_ae
  filter_upwards [hx, hy] with ω hxω hyω
  rw [hxω, hyω]

/-- Covariance of a measurable pair is measurable in the parameter. -/
theorem measurable_covariance {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : A × Ω → ℝ} (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun a => cov[fun ω => F (a, ω), fun ω => G (a, ω); P]) := by
  let f (a : A) := ∫ ω, F (a, ω) ∂P
  let g (a : A) := ∫ ω, G (a, ω) ∂P
  have hf : Measurable f := (hF.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hg : Measurable g := (hG.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have H := (hF.sub (hf.comp measurable_fst)).mul (hG.sub (hg.comp measurable_fst))
  exact (H.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

end KPZ
