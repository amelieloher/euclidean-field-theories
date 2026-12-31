module

public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Spatial differentiation of planar heat averages

Completing the square in the heat kernel writes the spatial dependence as a Gaussian
factor times an integral of exponential tilts. Each differentiation of a tilt inserts one
linear function of the integration variable. The Gaussian controls all such factors.
-/

open MeasureTheory Filter Set ContinuousLinearMap
open scoped RealInnerProductSpace Topology ContDiff Laplacian

noncomputable section

namespace KPZ.Foundations.HeightHeat

private def SubGaussian {E : Type*} [NormedAddCommGroup E] (F : Plane → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ y, ‖F y‖ ≤ K * Real.exp (ε * ‖y‖ ^ 2)

private theorem innerSL_norm_le_exp {ε : ℝ} (hε : 0 < ε) (y : Plane) :
    ‖innerSL ℝ y‖ ≤ (1 + ε⁻¹) * Real.exp (ε * ‖y‖ ^ 2) := by
  rw [innerSL_apply_norm]
  have h1 := Real.add_one_le_exp (ε * ‖y‖ ^ 2)
  have he : 1 ≤ Real.exp (ε * ‖y‖ ^ 2) := Real.one_le_exp (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
  rw [show ε⁻¹ * (ε * ‖y‖ ^ 2 + 1) = ‖y‖ ^ 2 + ε⁻¹ by field_simp] at h2
  rw [add_mul, one_mul]
  nlinarith only [he, h2, inv_nonneg.mpr hε.le, sq_nonneg (‖y‖ - 1)]

private theorem subGaussian_smulRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : SubGaussian F) :
    SubGaussian (fun y => (innerSL ℝ y).smulRight (F y)) := by
  intro ε hε
  obtain ⟨K, hK, hF⟩ := hF (ε / 2) (by positivity)
  refine ⟨(1 + (ε / 2)⁻¹) * K, by positivity, fun y => ?_⟩
  rw [norm_smulRight_apply]
  calc
    _ ≤ ((1 + (ε / 2)⁻¹) * Real.exp (ε / 2 * ‖y‖ ^ 2)) *
        (K * Real.exp (ε / 2 * ‖y‖ ^ 2)) :=
      mul_le_mul (innerSL_norm_le_exp (by positivity) y) (hF y)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, ← Real.exp_add]
      congr 2
      ring

private theorem tilt_domination {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} (hb : 0 < b) {F : Plane → E} (hF : SubGaussian F) (R : ℝ) :
    ∃ K : ℝ, ∀ x : Plane, ‖x‖ ≤ R → ∀ y,
      ‖Real.exp (⟪y, x⟫ - b * ‖y‖ ^ 2) • F y‖ ≤ K * Real.exp (-(b / 4) * ‖y‖ ^ 2) := by
  obtain ⟨K, hK, hF⟩ := hF (b / 4) (by positivity)
  refine ⟨K * Real.exp (R ^ 2 / b), fun x hx y => ?_⟩
  have hh : ⟪y, x⟫ ≤ R * ‖y‖ := by
    rw [mul_comm R]
    exact (real_inner_le_norm y x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hs : 0 ≤ b * (‖y‖ - R / b) ^ 2 := by positivity
  have ht : R * ‖y‖ ≤ b / 2 * ‖y‖ ^ 2 + R ^ 2 / b := by
    apply (le_of_mul_le_mul_left ?_ hb)
    field_simp [hb.ne'] at hs ⊢
    nlinarith only [hs, sq_nonneg R]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (⟪y, x⟫ - b * ‖y‖ ^ 2) *
        (K * Real.exp (b / 4 * ‖y‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (hF y) (Real.exp_pos _).le
    _ = K * Real.exp (⟪y, x⟫ - b * ‖y‖ ^ 2 + b / 4 * ‖y‖ ^ 2) := by
      rw [Real.exp_add]
      ring
    _ ≤ K * Real.exp (R ^ 2 / b + -(b / 4) * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hh, ht])) hK
    _ = _ := by rw [Real.exp_add, mul_assoc]

private theorem tilt_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} (hb : 0 < b) {F : Plane → E} (hm : StronglyMeasurable F) (hF : SubGaussian F)
    (x : Plane) :
    Integrable (fun y => Real.exp (⟪y, x⟫ - b * ‖y‖ ^ 2) • F y) := by
  obtain ⟨K, hK⟩ := tilt_domination hb hF ‖x‖
  refine ((integrable_gaussian (show 0 < b / 4 by positivity)).const_mul K).mono'
    (StronglyMeasurable.aestronglyMeasurable (StronglyMeasurable.smul ?_ hm))
    (ae_of_all _ (hK x le_rfl))
  exact Continuous.stronglyMeasurable (by fun_prop)

private theorem tilt_smulRight_measurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hm : StronglyMeasurable F) :
    StronglyMeasurable (fun y => (innerSL ℝ y).smulRight (F y)) := by
  have hc : Continuous (fun p : (Plane →L[ℝ] ℝ) × E => p.1.smulRight p.2) :=
    ((smulRightL ℝ Plane E).continuous.comp continuous_fst).clm_apply continuous_snd
  exact hc.comp_stronglyMeasurable ((innerSL ℝ).continuous.stronglyMeasurable.prodMk hm)

private theorem hasFDerivAt_tilt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b : ℝ} (hb : 0 < b) {F : Plane → E} (hm : StronglyMeasurable F)
    (hF : SubGaussian F) (x : Plane) :
    HasFDerivAt (fun z => ∫ y, Real.exp (⟪y, z⟫ - b * ‖y‖ ^ 2) • F y)
      (∫ y, Real.exp (⟪y, x⟫ - b * ‖y‖ ^ 2) • (innerSL ℝ y).smulRight (F y)) x := by
  let G (y : Plane) := (innerSL ℝ y).smulRight (F y)
  have hmG : StronglyMeasurable G := tilt_smulRight_measurable hm
  obtain ⟨K, hK⟩ := tilt_domination hb (subGaussian_smulRight hF) (‖x‖ + 1)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x 1)
    (bound := fun y => K * Real.exp (-(b / 4) * ‖y‖ ^ 2)) (Metric.ball_mem_nhds x zero_lt_one)
  · exact Eventually.of_forall fun z => (tilt_integrable hb hm hF z).aestronglyMeasurable
  · exact tilt_integrable hb hm hF x
  · exact (tilt_integrable hb hmG (subGaussian_smulRight hF) x).aestronglyMeasurable
  · refine ae_of_all _ fun y z hz => hK z ?_ y
    have hz' : ‖z - x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    calc
      ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (z - x) x
      _ ≤ ‖x‖ + 1 := by linarith only [hz']
  · exact (integrable_gaussian (show 0 < b / 4 by positivity)).const_mul K
  · refine ae_of_all _ fun y z _ => ?_
    have hlin : HasFDerivAt (fun w : Plane => ⟪y, w⟫ - b * ‖y‖ ^ 2) (innerSL ℝ y) z :=
      (innerSL ℝ y).hasFDerivAt.sub_const _
    convert hlin.exp.smul_const (F y) using 1
    ext w
    simp only [smul_apply, smulRight_apply]
    simp only [smul_smul, smul_eq_mul]

private theorem contDiff_tilt_nat (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {F : Plane → E}, StronglyMeasurable F → SubGaussian F →
      ContDiff ℝ n (fun z : Plane => ∫ y, Real.exp (⟪y, z⟫ - b * ‖y‖ ^ 2) • F y) := by
  induction n with
  | zero =>
    intro E _ _ _ F hm hF
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_tilt hb hm hF x).continuousAt)
  | succ n ih =>
    intro E _ _ _ F hm hF
    simp only [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hd (x : Plane) := hasFDerivAt_tilt hb hm hF x
    refine ⟨fun x => (hd x).differentiableAt, fun h => ?_, ?_⟩
    · exfalso
      exact WithTop.coe_ne_top h
    · rw [funext fun x => (hd x).fderiv]
      exact ih (tilt_smulRight_measurable hm) (subGaussian_smulRight hF)

private theorem contDiff_tilt {b : ℝ} (hb : 0 < b) {F : Plane → ℝ}
    (hm : StronglyMeasurable F) (hF : SubGaussian F) :
    ContDiff ℝ ∞ (fun z : Plane => ∫ y, Real.exp (⟪y, z⟫ - b * ‖y‖ ^ 2) • F y) :=
  contDiff_infty.mpr (fun n => contDiff_tilt_nat n hb hm hF)

private theorem subGaussian_of_bounded {g : Plane → ℝ} {B : ℝ}
    (hb : ∀ y, |g y| ≤ B) : SubGaussian g := by
  have hB := (abs_nonneg (g 0)).trans (hb 0)
  intro ε hε
  exact ⟨B, hB, fun y => (hb y).trans
    (le_mul_of_one_le_right hB (Real.one_le_exp (by positivity)))⟩

private def heatFactor (s : ℝ) (x : Plane) :=
  (2 * Real.pi * s)⁻¹ * Real.exp (-(2 * s)⁻¹ * ‖x‖ ^ 2)

private theorem kernel_factor {s : ℝ} (hs : 0 < s) (x y : Plane) :
    heatKernel s (x - y) = heatFactor s x *
      Real.exp (⟪y, s⁻¹ • x⟫ - (2 * s)⁻¹ * ‖y‖ ^ 2) := by
  simp only [heatKernel, heatFactor, mul_assoc, ← Real.exp_add, norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm x y]
  congr 2
  field_simp
  ring

private def weightedHeat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (F : Plane → E) (x : Plane) : E :=
  ∫ y, heatKernel s (x - y) • F y

private theorem weightedHeat_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) (F : Plane → E) (x : Plane) :
    weightedHeat s F x = heatFactor s x •
      ∫ y, Real.exp (⟪y, s⁻¹ • x⟫ - (2 * s)⁻¹ * ‖y‖ ^ 2) • F y := by
  unfold weightedHeat
  simp_rw [kernel_factor hs, mul_smul]
  rw [integral_smul]

private theorem weightedHeat_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) {F : Plane → E} (hm : StronglyMeasurable F) (hF : SubGaussian F)
    (x : Plane) : Integrable (fun y => heatKernel s (x - y) • F y) := by
  have hb : 0 < (2 * s)⁻¹ := by positivity
  simp_rw [kernel_factor hs, mul_smul]
  exact (tilt_integrable hb hm hF (s⁻¹ • x)).smul (heatFactor s x)

private theorem hasFDerivAt_factor {s : ℝ} (hs : 0 < s) (x : Plane) :
    HasFDerivAt (heatFactor s) ((-(heatFactor s x / s)) • innerSL ℝ x) x := by
  unfold heatFactor
  apply ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(2 * s)⁻¹)).exp).const_mul
    ((2 * Real.pi * s)⁻¹)).congr_fderiv
  ext e
  simp only [smul_apply, smul_eq_mul]
  field_simp
  ring

public theorem heatAverage_contDiff {s : ℝ} (hs : 0 < s) {g : Plane → ℝ} (hm : Measurable g)
    {B : ℝ} (hb : ∀ y, |g y| ≤ B) : ContDiff ℝ ∞ (heatAverage s g) := by
  change ContDiff ℝ ∞ (weightedHeat s g)
  have hb' : 0 < (2 * s)⁻¹ := by positivity
  have hu := contDiff_tilt hb' hm.stronglyMeasurable (subGaussian_of_bounded hb)
  rw [funext (weightedHeat_eq hs g)]
  have hp : ContDiff ℝ ∞ (heatFactor s) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))
  exact hp.smul (hu.comp (contDiff_const_smul s⁻¹))

private theorem subGaussian_shifted_inner {g : Plane → ℝ} (hg : SubGaussian g) (a e : Plane) :
    SubGaussian (fun y => ⟪y - a, e⟫ * g y) := by
  intro ε hε
  obtain ⟨K, hK, hbound⟩ := hg (ε / 2) (by positivity)
  have he (y : Plane) :
      |⟪y - a, e⟫| ≤ (1 + (ε / 2)⁻¹ + ‖a‖) * ‖e‖ * Real.exp (ε / 2 * ‖y‖ ^ 2) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hb (y : Plane) := innerSL_norm_le_exp (show 0 < ε / 2 by positivity) y
    simp only [innerSL_apply_norm] at hb
    have hexp : 1 ≤ Real.exp (ε / 2 * ‖y‖ ^ 2) := Real.one_le_exp (by positivity)
    have ha := mul_le_mul_of_nonneg_left hexp (norm_nonneg a)
    have hs := norm_sub_le y a
    calc
      _ ≤ ((1 + (ε / 2)⁻¹ + ‖a‖) * Real.exp (ε / 2 * ‖y‖ ^ 2)) * ‖e‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg e)
        rw [add_mul]
        linarith only [hb y, hs, ha]
      _ = _ := by ring
  refine ⟨(1 + (ε / 2)⁻¹ + ‖a‖) * ‖e‖ * K, by positivity, fun y => ?_⟩
  rw [norm_mul, Real.norm_eq_abs]
  calc
    _ ≤ _ := mul_le_mul (he y) (hbound y) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, ← Real.exp_add]
      congr 2
      ring

private theorem heatAverage_differential {s : ℝ} (hs : 0 < s) {g : Plane → ℝ}
    (hm : StronglyMeasurable g) (hg : SubGaussian g) (x e : Plane) :
    DifferentiableAt ℝ (heatAverage s g) x ∧
      fderiv ℝ (heatAverage s g) x e =
        s⁻¹ * heatAverage s (fun y => ⟪y - x, e⟫ * g y) x := by
  let b := (2 * s)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  let U (z : Plane) := ∫ y, Real.exp (⟪y, z⟫ - b * ‖y‖ ^ 2) • g y
  let D (z : Plane) := ∫ y, Real.exp (⟪y, z⟫ - b * ‖y‖ ^ 2) •
    (innerSL ℝ y).smulRight (g y)
  let L : Plane →L[ℝ] Plane := s⁻¹ • ContinuousLinearMap.id ℝ Plane
  have ht : HasFDerivAt U (D (L x)) (L x) := hasFDerivAt_tilt hb hm hg _
  have hd := (hasFDerivAt_factor hs x).mul (ht.comp x L.hasFDerivAt)
  have he : heatAverage s g = fun x => heatFactor s x * U (L x) :=
    funext (weightedHeat_eq hs g)
  rw [he]
  refine ⟨hd.differentiableAt, ?_⟩
  change fderiv ℝ (heatFactor s * (U ∘ L)) x e = _
  rw [hd.fderiv]
  simp only [Function.comp_apply, add_apply, smul_apply, comp_apply, smul_eq_mul,
    innerSL_apply_apply, L, id_apply]
  have hi := tilt_integrable hb (tilt_smulRight_measurable hm)
    (subGaussian_smulRight hg) (s⁻¹ • x)
  have heval : D (s⁻¹ • x) (s⁻¹ • e) =
      ∫ y, Real.exp (⟪y, s⁻¹ • x⟫ - b * ‖y‖ ^ 2) * (s⁻¹ * ⟪y, e⟫ * g y) := by
    unfold D
    rw [ContinuousLinearMap.integral_apply hi]
    simp only [smul_apply, smulRight_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_right]
  rw [heval]
  unfold U heatAverage
  simp_rw [kernel_factor hs x, smul_eq_mul]
  rw [← integral_const_mul, ← integral_mul_const, ← integral_const_mul]
  have hf := (tilt_integrable hb hm hg (s⁻¹ • x)).mul_const
    (-(heatFactor s x / s) * ⟪x, e⟫)
  have hi' := (ContinuousLinearMap.apply ℝ ℝ (s⁻¹ • e)).integrable_comp hi
  simp only [ContinuousLinearMap.apply_apply, smul_apply, smulRight_apply,
    innerSL_apply_apply, real_inner_smul_right, smul_eq_mul] at hi'
  simp_rw [real_inner_smul_right]
  rw [← integral_add (hi'.const_mul _) (by simpa only [smul_eq_mul, real_inner_smul_right] using hf)]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [inner_sub_left]
  ring

public theorem heatAverage_fderiv {s : ℝ} (hs : 0 < s) {g : Plane → ℝ}
    (hm : Measurable g) {B : ℝ} (hg : ∀ y, |g y| ≤ B) (x e : Plane) :
    fderiv ℝ (heatAverage s g) x e =
      s⁻¹ * heatAverage s (fun y => ⟪y - x, e⟫ * g y) x :=
  (heatAverage_differential hs hm.stronglyMeasurable (subGaussian_of_bounded hg) x e).2

private theorem log_heat_fderiv {s : ℝ} (hs : 0 < s) {g : Plane → ℝ}
    (hm : StronglyMeasurable g) (hg : SubGaussian g) {x : Plane}
    (hp : 0 < heatAverage s g x) (e : Plane) :
    fderiv ℝ (fun x => Real.log (heatAverage s g x)) x e =
      s⁻¹ * (heatAverage s (fun y => ⟪y - x, e⟫ * g y) x / heatAverage s g x) := by
  have hd := heatAverage_differential hs hm hg x e
  rw [(hd.1.hasFDerivAt.log hp.ne').fderiv, smul_apply, smul_eq_mul, hd.2]
  ring

public theorem log_heat_fderiv_of_bounded {s : ℝ} (hs : 0 < s) {g : Plane → ℝ}
    (hm : Measurable g) {B : ℝ} (hg : ∀ y, |g y| ≤ B) {x : Plane}
    (hp : 0 < heatAverage s g x) (e : Plane) :
    fderiv ℝ (fun x => Real.log (heatAverage s g x)) x e =
      s⁻¹ * (heatAverage s (fun y => ⟪y - x, e⟫ * g y) x / heatAverage s g x) :=
  log_heat_fderiv hs hm.stronglyMeasurable (subGaussian_of_bounded hg) hp e

private theorem heatAverage_inner_sub {s : ℝ} (hs : 0 < s) {g : Plane → ℝ}
    (hm : StronglyMeasurable g) (hg : SubGaussian g) (x a e : Plane) :
    heatAverage s (fun y => ⟪y - x, e⟫ * g y) x =
      heatAverage s (fun y => ⟪y - a, e⟫ * g y) x - ⟪x - a, e⟫ * heatAverage s g x := by
  have hi := weightedHeat_integrable hs hm hg x
  have hj := weightedHeat_integrable hs
    ((show Continuous (fun y : Plane => ⟪y - a, e⟫) by fun_prop).stronglyMeasurable.mul hm)
    (subGaussian_shifted_inner hg a e) x
  unfold heatAverage
  have hj' : Integrable (fun y => heatKernel s (x - y) * (⟪y - a, e⟫ * g y)) := hj
  have hi' : Integrable (fun y => ⟪x - a, e⟫ * (heatKernel s (x - y) * g y)) := hi.const_mul _
  rw [← integral_const_mul, ← integral_sub hj' hi']
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [inner_sub_left]
  ring

private theorem log_heat_hessian {s : ℝ} (hs : 0 < s) {g : Plane → ℝ}
    (hm : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B)
    (hp : ∀ x, 0 < heatAverage s g x) (x e : Plane) :
    let F (z : Plane) := Real.log (heatAverage s g z)
    fderiv ℝ (fderiv ℝ F) x e e + (fderiv ℝ F x e) ^ 2 =
      s⁻¹ ^ 2 * (heatAverage s (fun y => ⟪y - x, e⟫ ^ 2 * g y) x / heatAverage s g x) -
        s⁻¹ * ‖e‖ ^ 2 := by
  let F (z : Plane) := Real.log (heatAverage s g z)
  let A := heatAverage s g
  let G (y : Plane) := ⟪y - x, e⟫ * g y
  let N := heatAverage s G
  let S := heatAverage s (fun y => ⟪y - x, e⟫ ^ 2 * g y) x
  have hg := subGaussian_of_bounded hB
  have hG := subGaussian_shifted_inner hg x e
  have hGm : StronglyMeasurable G :=
    ((show Continuous (fun y : Plane => ⟪y - x, e⟫) by fun_prop).stronglyMeasurable.mul
      hm.stronglyMeasurable)
  have hF : ContDiff ℝ ∞ F := (heatAverage_contDiff hs hm hB).log (fun y => (hp y).ne')
  have hf (z : Plane) : fderiv ℝ F z e = s⁻¹ * (N z / A z - ⟪z - x, e⟫) := by
    change fderiv ℝ (fun z => Real.log (heatAverage s g z)) z e = _
    rw [log_heat_fderiv hs hm.stronglyMeasurable hg (hp z) e,
      heatAverage_inner_sub hs hm.stronglyMeasurable hg z x e]
    change s⁻¹ * ((N z - ⟪z - x, e⟫ * A z) / A z) = _
    have hz : A z ≠ 0 := (hp z).ne'
    field_simp
  have hA := heatAverage_differential hs hm.stronglyMeasurable hg x e
  have hN := heatAverage_differential hs hGm hG x e
  have hx : A x ≠ 0 := (hp x).ne'
  have hl : HasFDerivAt (fun z => ⟪z - x, e⟫) (innerSL ℝ e) x := by
    convert (innerSL ℝ e).hasFDerivAt.sub_const ⟪e, x⟫ using 1
    ext z
    rw [real_inner_comm, inner_sub_right]
    rfl
  have hAi : HasFDerivAt (fun z => (A z)⁻¹)
      (-(A x ^ 2)⁻¹ • fderiv ℝ A x) x :=
    (hasDerivAt_inv hx).comp_hasFDerivAt x hA.1.hasFDerivAt
  have hd := ((hN.1.hasFDerivAt.mul hAi).sub hl).const_mul s⁻¹
  change fderiv ℝ (fderiv ℝ F) x e e + (fderiv ℝ F x e) ^ 2 = _
  have hev := ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x
    ((hF.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiable_one x).hasFDerivAt).fderiv
  have hrew : fderiv ℝ (fun z => fderiv ℝ F z e) x e =
      fderiv ℝ (fderiv ℝ F) x e e := by
    have he := congrArg (fun L : Plane →L[ℝ] ℝ => L e) hev
    exact he
  change HasFDerivAt (fun z => s⁻¹ * (N z * (A z)⁻¹ - ⟪z - x, e⟫)) _ x at hd
  change _ = s⁻¹ ^ 2 * (S / A x) - s⁻¹ * ‖e‖ ^ 2
  rw [← hrew, funext hf, hf x]
  simp only [div_eq_mul_inv]
  rw [hd.fderiv]
  simp only [smul_apply, sub_apply, smul_eq_mul, innerSL_apply_apply,
    sub_self, inner_zero_left, sub_zero, real_inner_self_eq_norm_sq]
  have hA' : fderiv ℝ A x e = s⁻¹ * N x := hA.2
  have hN' : fderiv ℝ N x e = s⁻¹ * S := by
    rw [hN.2]
    congr 1
    unfold G S heatAverage
    apply integral_congr_ae
    exact ae_of_all _ fun y => by ring
  change s⁻¹ * (N x * (-(A x ^ 2)⁻¹ * fderiv ℝ A x e) +
    (A x)⁻¹ * fderiv ℝ N x e - ‖e‖ ^ 2) + (s⁻¹ * (N x * (A x)⁻¹)) ^ 2 = _
  rw [hA', hN']
  field_simp
  ring

private theorem heatAverage_inner2_integrable {s : ℝ} (hs : 0 < s) {g : Plane → ℝ}
    (hm : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) (x e : Plane) :
    Integrable (fun y => heatKernel s (x - y) * (⟪y - x, e⟫ ^ 2 * g y)) := by
  let G (y : Plane) := ⟪y - x, e⟫ * g y
  have hc : Continuous (fun y : Plane => ⟪y - x, e⟫) := by fun_prop
  have hmG : StronglyMeasurable G := hc.stronglyMeasurable.mul hm.stronglyMeasurable
  have hG := subGaussian_shifted_inner (subGaussian_of_bounded hB) x e
  have hh := weightedHeat_integrable hs (hc.stronglyMeasurable.mul hmG)
    (subGaussian_shifted_inner hG x e) x
  refine hh.congr (ae_of_all _ fun y => ?_)
  change heatKernel s (x - y) * (⟪y - x, e⟫ * (⟪y - x, e⟫ * g y)) = _
  ring

public theorem heatAverage_normsq_integrable {s : ℝ} (hs : 0 < s) {g : Plane → ℝ}
    (hm : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) (x : Plane) :
    Integrable (fun y => heatKernel s (x - y) * (‖y - x‖ ^ 2 * g y)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hi := integrable_finsetSum (s := Finset.univ) fun i _ =>
    heatAverage_inner2_integrable hs hm hB x (b i)
  refine hi.congr (ae_of_all _ fun y => ?_)
  simp only [← Finset.mul_sum, ← Finset.sum_mul, b.sum_sq_inner_left]

public theorem log_heat_laplacian {s : ℝ} (hs : 0 < s) {g : Plane → ℝ}
    (hm : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B)
    (hp : ∀ x, 0 < heatAverage s g x) (x : Plane) :
    let F (z : Plane) := Real.log (heatAverage s g z)
    Δ F x + ‖fderiv ℝ F x‖ ^ 2 =
      s⁻¹ ^ 2 * (heatAverage s (fun y => ‖y - x‖ ^ 2 * g y) x / heatAverage s g x) - 2 * s⁻¹ := by
  let F (z : Plane) := Real.log (heatAverage s g z)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let Q (i : Fin 2) := heatAverage s (fun y => ⟪y - x, b i⟫ ^ 2 * g y) x
  change Δ F x + ‖fderiv ℝ F x‖ ^ 2 = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis F b, b.norm_dual]
  change ((∑ i, iteratedFDeriv ℝ 2 F x ![b i, b i]) + ∑ i, fderiv ℝ F x (b i) ^ 2) = _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i : Fin 2, (s⁻¹ ^ 2 * (Q i / heatAverage s g x) - s⁻¹ * ‖b i‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ => log_heat_hessian hs hm hB hp x (b i)
    _ = _ := by
      have hsum : ∑ i, Q i = heatAverage s (fun y => ‖y - x‖ ^ 2 * g y) x := by
        unfold Q heatAverage
        rw [← integral_finsetSum _ (fun i _ => heatAverage_inner2_integrable hs hm hB x (b i))]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          simp only [← Finset.mul_sum, ← Finset.sum_mul, b.sum_sq_inner_left]
      simp only [b.norm_eq_one, one_pow, mul_one, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_div, hsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

end KPZ.Foundations.HeightHeat
