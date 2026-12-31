module

import KPZ.Proofs.Common.ObservationTime
public import KPZ.Defs.MatrixMeasurements
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Estimates for the averaged covariance deficit in Steps 1 and 2 of the proof of Proposition 7.5.
Taylor's bound is applied to the covariance before integrating in observation time. -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZ.Measurements

private theorem time_atom (τ : ℝ) :
    0 < scaledObservationTimeLaw τ ({τ} : Set ℝ) := by
  rw [scaledObservationTimeLaw, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have he : ({1} : Set ℝ) ⊆ (fun t => τ * t) ⁻¹' ({τ} : Set ℝ) := by
    intro x hx
    simp only [mem_singleton_iff] at hx
    simp [hx]
  exact (by rw [Foundations.observationTimeLawFacts.2.2.1]; positivity :
    0 < observationTimeLaw ({1} : Set ℝ)).trans_le (measure_mono he)

private theorem time_integrable {τ : ℝ} (hτ : 0 ≤ τ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 τ)) : Integrable f (scaledObservationTimeLaw τ) := by
  let : IsProbabilityMeasure (scaledObservationTimeLaw τ) :=
    KPZ.scaledObservationTimeLaw_probability τ
  rw [← Measure.restrict_eq_self_of_ae_mem (KPZ.scaledObservationTimeLaw_ae_mem hτ)]
  exact hf.integrableOn_compact isCompact_Icc

private theorem time_first_moment_pos {τ : ℝ} (hτ : 0 < τ) :
    0 < ∫ t, t ∂scaledObservationTimeLaw τ := by
  have hi := time_integrable hτ.le (f := id) continuous_id.continuousOn
  refine (integral_pos_iff_support_of_nonneg_ae ((KPZ.scaledObservationTimeLaw_ae_mem hτ.le).mono
    fun _ ht => ht.1) hi).2 ?_
  exact (time_atom τ).trans_le (measure_mono (singleton_subset_iff.mpr hτ.ne'))

@[expose] public noncomputable def covarianceDeficit (τ : ℝ) (f : ℝ → ℝ) (N : ℝ) : ℝ :=
  2 * ∫ t, (f 0 - f (N * t)) ∂scaledObservationTimeLaw τ

@[expose] public noncomputable def covarianceDeficitCoeff (τ : ℝ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  -(2 / (j.factorial : ℝ)) * ∫ t, t ^ j * iteratedDerivWithin j f (Ici 0) t
    ∂scaledObservationTimeLaw τ

private theorem time_comp_integrable {τ N : ℝ} (hτ : 0 ≤ τ) (hN : 0 ≤ N)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    Integrable (fun t => f (N * t)) (scaledObservationTimeLaw τ) :=
  time_integrable hτ (hf.comp (continuous_const.mul continuous_id).continuousOn
    (fun _ ht => mul_nonneg hN ht.1))

public theorem covarianceDeficit_strictMono {τ : ℝ} (hτ : 0 < τ)
    {f : ℝ → ℝ} (hm : StrictAntiOn f (Ici 0)) (hc : ContinuousOn f (Ici 0)) :
    StrictMonoOn (covarianceDeficit τ f) (Ici 0) := by
  intro N hN M hM hNM
  let ν := scaledObservationTimeLaw τ
  let : IsProbabilityMeasure (scaledObservationTimeLaw τ) :=
    KPZ.scaledObservationTimeLaw_probability τ
  have hNf := time_comp_integrable hτ.le hN hc
  have hMf := time_comp_integrable hτ.le hM hc
  have hp : 0 < ∫ t, (f (N * t) - f (M * t)) ∂ν := by
    apply (integral_pos_iff_support_of_nonneg_ae ?_ (hNf.sub hMf)).2
    · have hpos : 0 < f (N * τ) - f (M * τ) :=
        sub_pos.mpr (hm (mul_nonneg hN hτ.le) (mul_nonneg hM hτ.le)
          (mul_lt_mul_of_pos_right hNM hτ))
      exact (time_atom τ).trans_le (measure_mono (singleton_subset_iff.mpr hpos.ne'))
    · exact (KPZ.scaledObservationTimeLaw_ae_mem hτ.le).mono fun t ht =>
        sub_nonneg.mpr (hm.antitoneOn (mul_nonneg hN ht.1) (mul_nonneg hM ht.1)
          (mul_le_mul_of_nonneg_right hNM.le ht.1))
  rw [integral_sub hNf hMf] at hp
  unfold covarianceDeficit
  rw [integral_sub (integrable_const _) hNf, integral_sub (integrable_const _) hMf]
  linarith

private theorem derivative_slope {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ x ∈ Ioo a b, derivWithin f (Ici 0) x = (f b - f a) / (b - a) := by
  have hcont := hf.continuousOn.mono (show Icc a b ⊆ Ici 0 from fun _ hx => ha.trans hx.1)
  have hd (x : ℝ) (hx : x ∈ Ioo a b) : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (Ici_mem_nhds (ha.trans_lt hx.1))).differentiableAt (by norm_num)
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope f hab hcont (fun x hx => (hd x hx).differentiableWithinAt)
  exact ⟨x, hx, (derivWithin_of_mem_nhds (Ici_mem_nhds (ha.trans_lt hx.1))).trans he⟩

private theorem deficit_point_bounds {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Ici 0))
    {b C : ℝ} (hlo : ∀ x ∈ Icc (0 : ℝ) 2, b ≤ -derivWithin f (Ici 0) x)
    (hhi : ∀ x ∈ Icc (0 : ℝ) 2, |derivWithin f (Ici 0) x| ≤ C)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    b * (y - x) ≤ f x - f y ∧ f x - f y ≤ C * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨z, hz, he⟩ := derivative_slope hf hx hxy
  have hm : z ∈ Icc (0 : ℝ) 2 := ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩
  have he' := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ -derivWithin f (Ici 0) z * (y - x) :=
        mul_le_mul_of_nonneg_right (hlo z hm) (sub_nonneg.mpr hxy.le)
      _ = _ := by rw [neg_mul, he']; ring
  · calc
      _ = -derivWithin f (Ici 0) z * (y - x) := by rw [neg_mul, he']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hhi z hm)) (sub_nonneg.mpr hxy.le)

public theorem covarianceDeficit_slopes {τ b C : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Ici 0))
    (hlo : ∀ x ∈ Icc (0 : ℝ) 2, b ≤ -derivWithin f (Ici 0) x)
    (hhi : ∀ x ∈ Icc (0 : ℝ) 2, |derivWithin f (Ici 0) x| ≤ C)
    {N M : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M) (hM : M ≤ 2) :
    (2 * b * (∫ t, t ∂scaledObservationTimeLaw τ)) * (M - N) ≤
      covarianceDeficit τ f M - covarianceDeficit τ f N ∧
    covarianceDeficit τ f M - covarianceDeficit τ f N ≤
      (2 * C * (∫ t, t ∂scaledObservationTimeLaw τ)) * (M - N) := by
  let ν := scaledObservationTimeLaw τ
  let : IsProbabilityMeasure (scaledObservationTimeLaw τ) :=
    KPZ.scaledObservationTimeLaw_probability τ
  have hi := time_integrable hτ.le (f := id) continuous_id.continuousOn
  have hNf := time_comp_integrable hτ.le hN hf.continuousOn
  have hMf := time_comp_integrable hτ.le (hN.trans hNM) hf.continuousOn
  have hi' := hNf.sub hMf
  have he : covarianceDeficit τ f M - covarianceDeficit τ f N =
      2 * ∫ t, (f (N * t) - f (M * t)) ∂ν := by
    unfold covarianceDeficit
    rw [integral_sub (integrable_const _) hNf, integral_sub (integrable_const _) hMf,
      integral_sub hNf hMf]
    ring
  have hp : ∀ᵐ t ∂ν, b * (M - N) * t ≤ f (N*t) - f (M*t) ∧
      f (N*t) - f (M*t) ≤ C * (M - N) * t := by
    filter_upwards [KPZ.scaledObservationTimeLaw_ae_mem hτ.le] with t ht
    have H := deficit_point_bounds hf hlo hhi (mul_nonneg hN ht.1)
      (mul_le_mul_of_nonneg_right hNM ht.1)
      ((mul_le_of_le_one_right (hN.trans hNM) (ht.2.trans hτ₁)).trans hM)
    simpa only [mul_sub_right_distrib, mul_assoc] using H
  have hb := integral_mono_ae (hi.const_mul (b * (M - N))) hi' (hp.mono fun _ h => h.1)
  have hC := integral_mono_ae hi' (hi.const_mul (C * (M - N))) (hp.mono fun _ h => h.2)
  rw [integral_const_mul] at hb hC
  rw [he]
  change _ ≤ _ ∧ _ ≤ _
  change b * (M - N) * (∫ t, t ∂ν) ≤ ∫ t, (f (N*t) - f (M*t)) ∂ν at hb
  change (∫ t, (f (N*t) - f (M*t)) ∂ν) ≤ C * (M - N) * ∫ t, t ∂ν at hC
  constructor <;> nlinarith only [hb, hC]

public theorem covarianceDeficit_zero (τ : ℝ) (f : ℝ → ℝ) :
    covarianceDeficit τ f 0 = 0 := by simp [covarianceDeficit]

public theorem covarianceDeficit_slope_pos {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) :
    0 < 2 * b * ∫ t, t ∂scaledObservationTimeLaw τ :=
  mul_pos (mul_pos two_pos hb) (time_first_moment_pos hτ)

private theorem covariance_taylor {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Ici 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin 3 f (Ici 0) x| ≤ C)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) (hy : y ∈ Icc (0 : ℝ) 2) :
    |f y - (f x + iteratedDerivWithin 1 f (Ici 0) x * (y - x) +
      (iteratedDerivWithin 2 f (Ici 0) x / 2) * (y - x)^2)| ≤ C * |y - x|^3 := by
  by_cases hxy : x = y
  · subst y
    simp
  have hs : uIcc x y ⊆ Ici 0 := fun _ hz => (le_min hx.1 hy.1).trans hz.1
  have he (j : ℕ) (hj : j ≤ 3) (z : ℝ) (hz : z ∈ uIcc x y) :
      iteratedDerivWithin j f (uIcc x y) z = iteratedDerivWithin j f (Ici 0) z := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hs (uniqueDiffOn_uIcc hxy) (uniqueDiffOn_Ici _)
      (hf.of_le (by exact_mod_cast hj)) hz]
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 2 f (uIcc x y)) (uIcc x y) :=
    (hf.mono hs).differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_uIcc hxy)
  obtain ⟨z, hz, h⟩ := taylor_mean_remainder_lagrange (n := 2) hxy
    ((hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).mono hs) (hdiff.mono Ioo_subset_Icc_self)
  rw [he 3 le_rfl _ (Ioo_subset_Icc_self hz)] at h
  have hz' : z ∈ Icc (0 : ℝ) 2 :=
    ⟨(le_min hx.1 hy.1).trans hz.1.le, hz.2.le.trans (max_le hx.2 hy.2)⟩
  have hp : taylorWithinEval f 2 (uIcc x y) x y =
      f x + iteratedDerivWithin 1 f (Ici 0) x * (y - x) +
        iteratedDerivWithin 2 f (Ici 0) x / 2 * (y - x)^2 := by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval]
    change f x + _ • iteratedDerivWithin 1 f (uIcc x y) x +
      _ • iteratedDerivWithin 2 f (uIcc x y) x = _
    rw [he 1 (by decide) x left_mem_uIcc, he 2 (by decide) x left_mem_uIcc]
    norm_num [Nat.factorial, smul_eq_mul]
    ring
  rw [← hp, h, abs_div, abs_mul, abs_pow]
  norm_num [Nat.factorial]
  have hle := mul_le_mul_of_nonneg_right (hb z hz') (pow_nonneg (abs_nonneg (y - x)) 3)
  nlinarith only [hle, mul_nonneg hC (pow_nonneg (abs_nonneg (y - x)) 3)]

private theorem time_coeff_integrable {τ : ℝ} (hτ : 0 ≤ τ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Ici 0)) {j : ℕ} (hj : j ≤ 3) :
    Integrable (fun t => t ^ j * iteratedDerivWithin j f (Ici 0) t)
      (scaledObservationTimeLaw τ) :=
  time_integrable hτ ((continuous_id.pow j).continuousOn.mul
    ((hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Ici _)).mono
      (fun _ ht => ht.1)))

public theorem covarianceDeficit_coeff_pos {τ b : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Ici 0))
    (hlo : ∀ x ∈ Icc (0 : ℝ) 2, b ≤ -derivWithin f (Ici 0) x) :
    2 * b * (∫ t, t ∂scaledObservationTimeLaw τ) ≤ covarianceDeficitCoeff τ f 1 := by
  let ν := scaledObservationTimeLaw τ
  have ht := time_integrable hτ.le (f := id) continuous_id.continuousOn
  have H := integral_mono_ae
    (ht.const_mul b) ((time_coeff_integrable hτ.le hf (j := 1) (by decide)).neg)
    (μ := ν) (by
      filter_upwards [KPZ.scaledObservationTimeLaw_ae_mem hτ.le] with t hs
      have hb := hlo t ⟨hs.1, hs.2.trans (hτ₁.trans (by norm_num))⟩
      simp only [Pi.neg_apply, pow_one, iteratedDerivWithin_one]
      change b * t ≤ -(t * derivWithin f (Ici 0) t)
      linarith only [mul_le_mul_of_nonneg_right hb hs.1])
  simp only [Pi.neg_apply] at H
  rw [integral_neg, integral_const_mul] at H
  unfold covarianceDeficitCoeff
  norm_num [Nat.factorial] at *
  change b * (∫ t, t ∂ν) ≤ -(∫ t, t * derivWithin f (Ici 0) t ∂ν) at H
  nlinarith only [H]

public theorem covarianceDeficit_coeff_bound {τ C : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Ici 0)) (hg : ContDiffOn ℝ 3 g (Ici 0))
    {j : ℕ} (hj : j ≤ 3)
    (hb : ∀ t ∈ Icc (0 : ℝ) 2,
      |iteratedDerivWithin j f (Ici 0) t - iteratedDerivWithin j g (Ici 0) t| ≤ C) :
    |covarianceDeficitCoeff τ f j - covarianceDeficitCoeff τ g j| ≤ 2 * C := by
  let ν := scaledObservationTimeLaw τ
  let : IsProbabilityMeasure ν := KPZ.scaledObservationTimeLaw_probability τ
  have hi := time_coeff_integrable hτ.le hf hj
  have hi' := time_coeff_integrable hτ.le hg hj
  unfold covarianceDeficitCoeff
  rw [← mul_sub, ← integral_sub hi hi', abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have he : |∫ t, (t ^ j * iteratedDerivWithin j f (Ici 0) t -
        t ^ j * iteratedDerivWithin j g (Ici 0) t) ∂ν| ≤ C := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq (by simp [Measure.real])
    filter_upwards [KPZ.scaledObservationTimeLaw_ae_mem hτ.le] with t ht
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
    calc
      _ ≤ t ^ j * C := mul_le_mul_of_nonneg_left (hb t ⟨ht.1, ht.2.trans (hτ₁.trans (by norm_num))⟩)
        (pow_nonneg ht.1 _)
      _ ≤ C := mul_le_of_le_one_left ((abs_nonneg _).trans (hb t
        ⟨ht.1, ht.2.trans (hτ₁.trans (by norm_num))⟩)) (pow_le_one₀ ht.1 (ht.2.trans hτ₁))
  have hk : (2 : ℝ) / j.factorial ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast Nat.factorial_pos j)
  exact mul_le_mul hk he (abs_nonneg _) two_pos.le

public theorem covarianceDeficit_taylor {τ C : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Ici 0)) (hC : 0 ≤ C)
    (hb : ∀ x ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin 3 f (Ici 0) x| ≤ C)
    {N : ℝ} (hN : N ∈ Icc (0 : ℝ) 2) :
    |covarianceDeficit τ f N - covarianceDeficit τ f 1 -
        (covarianceDeficitCoeff τ f 1 * (N - 1) + covarianceDeficitCoeff τ f 2 * (N - 1)^2)| ≤
      2 * C * |N - 1|^3 := by
  let ν := scaledObservationTimeLaw τ
  let : IsProbabilityMeasure ν := KPZ.scaledObservationTimeLaw_probability τ
  let r (t : ℝ) := f (N*t) - (f t + iteratedDerivWithin 1 f (Ici 0) t * ((N - 1)*t) +
    iteratedDerivWithin 2 f (Ici 0) t / 2 * ((N - 1)*t)^2)
  have he (t : ℝ) : r t = f (N*t) - (f (1*t) +
      (N - 1) * (t ^ 1 * iteratedDerivWithin 1 f (Ici 0) t) +
      ((N - 1)^2 / 2) * (t ^ 2 * iteratedDerivWithin 2 f (Ici 0) t)) := by
    dsimp only [r]
    rw [one_mul]
    ring
  have hi := time_comp_integrable hτ.le hN.1 hf.continuousOn
  have hi₀ := time_comp_integrable hτ.le zero_le_one hf.continuousOn
  have hi₁ := (time_coeff_integrable hτ.le hf (j := 1) (by decide)).const_mul (N - 1)
  have hi₂ := (time_coeff_integrable hτ.le hf (j := 2) (by decide)).const_mul ((N - 1)^2 / 2)
  have hEq : covarianceDeficit τ f N - covarianceDeficit τ f 1 -
        (covarianceDeficitCoeff τ f 1 * (N - 1) + covarianceDeficitCoeff τ f 2 * (N - 1)^2) =
      -2 * ∫ t, r t ∂ν := by
    let : IsProbabilityMeasure (scaledObservationTimeLaw τ) :=
      KPZ.scaledObservationTimeLaw_probability τ
    have hrEq : r = (fun t => f (N*t)) - (((fun t => f (1*t)) +
        (fun t => (N - 1) * (t ^ 1 * iteratedDerivWithin 1 f (Ici 0) t))) +
        (fun t => (N - 1)^2 / 2 * (t ^ 2 * iteratedDerivWithin 2 f (Ici 0) t))) :=
      funext he
    unfold covarianceDeficit covarianceDeficitCoeff
    dsimp only [ν]
    rw [hrEq, integral_sub' hi ((hi₀.add hi₁).add hi₂),
      integral_add' (hi₀.add hi₁) hi₂, integral_add' hi₀ hi₁,
      integral_sub (integrable_const _) hi, integral_sub (integrable_const _) hi₀,
      integral_const_mul, integral_const_mul]
    norm_num [Nat.factorial]
    ring
  rw [hEq, abs_mul, abs_neg, abs_of_nonneg two_pos.le]
  have hr : |∫ t, r t ∂ν| ≤ C * |N-1|^3 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := C * |N-1|^3) ?_).trans_eq (by simp [Measure.real])
    filter_upwards [KPZ.scaledObservationTimeLaw_ae_mem hτ.le] with t ht
    have ht₁ := ht.2.trans hτ₁
    have hx : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, ht₁.trans (by norm_num)⟩
    have hy : N*t ∈ Icc (0 : ℝ) 2 :=
      ⟨mul_nonneg hN.1 ht.1, (mul_le_of_le_one_right hN.1 ht₁).trans hN.2⟩
    have hh := covariance_taylor hf hC hb hx hy
    rw [show N*t - t = (N - 1)*t by ring] at hh
    change |r t| ≤ _ at hh
    rw [abs_mul, abs_of_nonneg ht.1, mul_pow] at hh
    rw [Real.norm_eq_abs]
    refine hh.trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1 ht₁)
  linarith only [hr]

end KPZ.Measurements
