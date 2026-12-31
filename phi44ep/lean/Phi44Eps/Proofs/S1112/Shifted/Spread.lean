module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Mathlib.MeasureTheory.Integral.Prod
import Phi44Eps.Proofs.S1112.Free.Heat

/-!
# The measure `∫_s^r 𝒫_t * Q_t dt/t`

Paper `paper/phi44eps.tex`, line 4411. The density `spreadDensity ε s r` is an integral over `t ∈ (s,r)` and over the points `y` of `P_*` of the functions `t⁻¹ χ̄_* t^α Q_t(x - ty)`. This function of `(t,y)` and `x` is integrable, so the
Fourier transform of the density is `∫_s^r Q̂_t(q) 𝒫̂_t(q) dt/t`.
-/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.Shifted

variable {ε s r : ℝ}

private theorem cutDensity_eq (ε t : ℝ) (x : Space) : cutDensity ε t x = alphaExp ε * cutMass ε t * FreeField.heat (t ^ 2) x := rfl

private theorem integrable_cutDensity (ε : ℝ) {t : ℝ} (ht : 0 < t) : Integrable (cutDensity ε t) := (FreeField.integrable_heat (pow_pos ht 2)).const_mul _

/-- The transform of `Q_t(x - a)`. -/
private theorem integral_cos_shift (ε : ℝ) {t : ℝ} (ht : 0 < t) (q a : Space) : ∫ x, Real.cos ⟪q, x⟫ * cutDensity ε t (x - a) = cutDensityFourier ε t q * Real.cos ⟪q, a⟫ := by
  have h1 : ∫ x, Real.cos ⟪q, x⟫ * cutDensity ε t (x - a) = ∫ x, Real.cos ⟪q, x + a⟫ * cutDensity ε t x := by
    rw [← integral_add_right_eq_self (μ := (volume : Measure Space)) (fun x => Real.cos ⟪q, x⟫ * cutDensity ε t (x - a)) a]
    simp only [add_sub_cancel_right]
  have hi := integrable_cutDensity ε ht
  have i1 : Integrable fun x : Space => Real.cos ⟪q, x⟫ * cutDensity ε t x := hi.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => Real.abs_cos_le_one _)
  have i2 : Integrable fun x : Space => Real.sin ⟪q, x⟫ * cutDensity ε t x := hi.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => Real.abs_sin_le_one _)
  have h2 : ∫ x : Space, Real.sin ⟪q, x⟫ * cutDensity ε t x = 0 := by
    have h := integral_neg_eq_self (fun x : Space => Real.sin ⟪q, x⟫ * cutDensity ε t x) volume
    simp only [inner_neg_right, Real.sin_neg, cutDensity, spaceHeatKernel, norm_neg, neg_mul, integral_neg] at h ⊢
    linarith
  have h3 : ∫ x : Space, Real.cos ⟪q, x⟫ * cutDensity ε t x = cutDensityFourier ε t q := by
    have h := FreeField.integral_heat_cos (pow_pos ht 2) q
    rw [cutDensityFourier, ← h, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [cutDensity_eq]
    ring
  rw [h1, ← h3]
  have h4 (x : Space) : Real.cos ⟪q, x + a⟫ * cutDensity ε t x = Real.cos ⟪q, x⟫ * cutDensity ε t x * Real.cos ⟪q, a⟫ - Real.sin ⟪q, x⟫ * cutDensity ε t x * Real.sin ⟪q, a⟫ := by
    rw [inner_add_right, Real.cos_add]
    ring
  simp only [h4]
  rw [integral_sub (i1.mul_const _) (i2.mul_const _), integral_mul_const, integral_mul_const, h2, zero_mul, sub_zero]

/-- `t⁻¹ χ̄_* t^α Q_t(x - ty)`. -/
private noncomputable def layer (ε : ℝ) (p : ℝ × Space) (x : Space) : ℝ := fixedScaledChi ε * p.1 ^ alphaExp ε / p.1 * cutDensity ε p.1 (x - p.1 • p.2)

private theorem measurable_layer (ε : ℝ) : Measurable fun z : (ℝ × Space) × Space => layer ε z.1 z.2 := by
  unfold layer cutDensity cutMass spaceHeatKernel
  fun_prop

variable (hχ : 0 ≤ fixedScaledChi ε) (hε : 0 ≤ ε) (hε1 : ε < 1)

include hχ hε hε1

omit hχ in
private theorem cutDensity_nonneg {t : ℝ} (ht : 0 < t) (x : Space) : 0 ≤ cutDensity ε t x :=
  mul_nonneg (mul_nonneg (by unfold alphaExp; linarith) (div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith))).le) (spaceHeatKernel_nonneg _ _)

private theorem layer_nonneg {p : ℝ × Space} (hp : 0 < p.1) (x : Space) : 0 ≤ layer ε p x :=
  mul_nonneg (div_nonneg (mul_nonneg hχ (Real.rpow_nonneg hp.le _)) hp.le) (cutDensity_nonneg hε hε1 hp _)

omit hχ hε hε1 in
private theorem integral_cos_layer {p : ℝ × Space} (hp : 0 < p.1) (q : Space) :
    ∫ x, Real.cos ⟪q, x⟫ * layer ε p x = cutDensityFourier ε p.1 q / p.1 * (fixedScaledChi ε * p.1 ^ alphaExp ε * Real.cos ⟪q, p.1 • p.2⟫) := by
  simp only [layer, mul_left_comm (Real.cos _)]
  rw [integral_const_mul, integral_cos_shift ε hp]
  ring

omit hχ hε in
private theorem integral_layer {p : ℝ × Space} (hp : 0 < p.1) : ∫ x, layer ε p x = alphaExp ε * fixedMass ε / p.1 := by
  have h := integral_cos_layer (ε := ε) hp 0
  have hd : 0 < cutMass ε p.1 := div_pos (Real.rpow_pos_of_pos hp _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith))
  simp only [inner_zero_left, Real.cos_zero, one_mul, cutDensityFourier, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, Real.exp_zero, mul_one,
    fixedScaledChi_mul_rpow ε hp] at h
  rw [h]
  field_simp

variable [IsProbabilityMeasure (fixedProfile ε)] (hs : 0 < s) (hsr : s < r)

include hs hsr

/-- The measure of the variables `(t, y)`. -/
private noncomputable abbrev base (ε s r : ℝ) : Measure (ℝ × Space) := (volume.restrict (Ioc s r)).prod (fixedProfile ε)

omit hχ hε hε1 hsr in
private theorem ae_base : ∀ᵐ p ∂base ε s r, 0 < p.1 ∧ s ≤ p.1 := by
  refine (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc s r)) (ν := fixedProfile ε)).ae (p := fun t => 0 < t ∧ s ≤ t) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ⟨hs.trans ht.1, ht.1.le⟩

omit hsr in
private theorem integrable_layer : Integrable (fun z : (ℝ × Space) × Space => layer ε z.1 z.2) ((base ε s r).prod volume) := by
  rw [integrable_prod_iff (measurable_layer ε).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_base hs] with p hp
    exact ((integrable_cutDensity ε hp.1).comp_sub_right (p.1 • p.2)).const_mul _
  · have hy : 0 ≤ |alphaExp ε * fixedMass ε| / s := by positivity
    refine .of_bound (measurable_layer ε).norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable (|alphaExp ε * fixedMass ε| / s) ?_
    filter_upwards [ae_base hs] with p hp
    have e : ∫ x, ‖layer ε p x‖ = alphaExp ε * fixedMass ε / p.1 := by
      rw [← integral_layer hε1 hp.1]
      exact integral_congr_ae (.of_forall fun x => Real.norm_of_nonneg (layer_nonneg hχ hε hε1 hp.1 x))
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hp.1]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hs hp.2

omit hε hε1 in
/-- The density is an integral over `(t, y)`, for almost every `x`. -/
private theorem spreadDensity_eq {x : Space} (hx : Integrable (fun p => layer ε p x) (base ε s r)) : spreadDensity ε s r x = ∫ p, layer ε p x ∂base ε s r := by
  rw [integral_prod _ hx, spreadDensity, intervalIntegral.integral_of_le hsr.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have ht0 : 0 < t := hs.trans ht.1
  have hc : Continuous fun y : Space => cutDensity ε t (x - y) := by unfold cutDensity spaceHeatKernel; fun_prop
  simp only [layer]
  rw [integral_const_mul, fixedCutCov, integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg hχ (Real.rpow_nonneg ht0.le _)), smul_eq_mul,
    integral_map (by fun_prop) hc.aestronglyMeasurable]
  ring

private theorem ae_spreadDensity : ∀ᵐ x : Space, spreadDensity ε s r x = ∫ p, layer ε p x ∂base ε s r := by
  filter_upwards [(integrable_layer hχ hε hε1 hs).prod_left_ae] with x hx
  exact spreadDensity_eq hχ hs hsr hx

theorem integrable_spreadDensity : Integrable (spreadDensity ε s r) :=
  (integrable_layer hχ hε hε1 hs).integral_prod_right.congr ((ae_spreadDensity hχ hε hε1 hs hsr).mono fun _ h => h.symm)

omit [IsProbabilityMeasure (fixedProfile ε)] hχ in
theorem spreadDensity_nonneg (x : Space) : 0 ≤ spreadDensity ε s r x := by
  rw [spreadDensity, intervalIntegral.integral_of_le hsr.le]
  refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
  have ht0 : 0 < t := hs.trans ht.1
  exact div_nonneg (integral_nonneg fun y => cutDensity_nonneg hε hε1 ht0 _) ht0.le

/-- The Fourier transform of the density of `∫_s^r 𝒫_t * Q_t dt/t`. -/
theorem integral_cos_spreadDensity (q : Space) :
    ∫ x, Real.cos ⟪q, x⟫ * spreadDensity ε s r x = ∫ t in s..r, cutDensityFourier ε t q * measureFourier (fixedCutCov ε t) q / t := by
  have hi : Integrable (fun z : (ℝ × Space) × Space => Real.cos ⟪q, z.2⟫ * layer ε z.1 z.2) ((base ε s r).prod volume) :=
    (integrable_layer hχ hε hε1 hs).bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => Real.abs_cos_le_one _)
  have h1 : ∫ x, Real.cos ⟪q, x⟫ * spreadDensity ε s r x = ∫ x, ∫ p, Real.cos ⟪q, x⟫ * layer ε p x ∂base ε s r := by
    refine integral_congr_ae ((ae_spreadDensity hχ hε hε1 hs hsr).mono fun x hx => ?_)
    simp only [hx]
    rw [integral_const_mul]
  have h2 : ∫ p, (∫ x, Real.cos ⟪q, x⟫ * layer ε p x) ∂base ε s r =
      ∫ p, cutDensityFourier ε p.1 q / p.1 * (fixedScaledChi ε * p.1 ^ alphaExp ε * Real.cos ⟪q, p.1 • p.2⟫) ∂base ε s r :=
    integral_congr_ae ((ae_base hs).mono fun p hp => integral_cos_layer hp.1 q)
  have h3 : Integrable (fun p : ℝ × Space => cutDensityFourier ε p.1 q / p.1 * (fixedScaledChi ε * p.1 ^ alphaExp ε * Real.cos ⟪q, p.1 • p.2⟫)) (base ε s r) :=
    hi.integral_prod_left.congr ((ae_base hs).mono fun p hp => integral_cos_layer hp.1 q)
  rw [h1, ← integral_integral_swap hi, h2, integral_prod _ h3, intervalIntegral.integral_of_le hsr.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have ht0 : 0 < t := hs.trans ht.1
  have hc : Continuous fun y : Space => Real.cos ⟪q, y⟫ := by fun_prop
  simp only [integral_const_mul]
  rw [measureFourier, fixedCutCov, integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg hχ (Real.rpow_nonneg ht0.le _)), smul_eq_mul,
    integral_map (by fun_prop) hc.aestronglyMeasurable]
  ring

end Phi44Eps.Proofs.Shifted
