module

import KPZ.Proofs.Sec05.Gauss.GaussianIBP
import KPZ.Proofs.Sec05.Gauss.GroundState
public import KPZ.Proofs.Sec05.Gauss.Projection
import KPZ.Proofs.Sec05.Gauss.GaussianMomentBounds

/-!
Step 3: the free mixed term vanishes, and the two perturbation terms
are bounded by Cauchy–Schwarz.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff RealInnerProductSpace

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem gauss_free_mixed {p : E → ℝ} (hp : GaussBoundedTest p) :
    gaussOscillatorForm (fun _ => 1) (fun _ => 0) (gaussWave E) (fun x => gaussWave E x * p x) = 0 := by
  let μ := stdGaussian E
  let φ := gaussWave E
  let g (x : E) := φ x * p x
  let d := (Module.finrank ℝ E : ℝ)
  obtain ⟨K, hK, h₀, h₁⟩ := hp.bounded
  have H := gauss_radial_ibp hp.smooth hK h₀ h₁
  have hD (x : E) : fderiv ℝ g x = φ x • fderiv ℝ p x + p x • fderiv ℝ φ x :=
    fderiv_fun_mul (gauss_wave_smooth.differentiable (by simp) x)
      (hp.smooth.differentiable one_ne_zero x)
  have he (x : E) :
      inner ℝ (gradient φ x) (gradient g x) + (‖x‖ ^ 2 / 4 - d / 2) * φ x * g x =
        φ x ^ 2 * ((1 / 2) * ((‖x‖ ^ 2 - d) * p x - fderiv ℝ p x x)) := by
    rw [gauss_wave_gradient, real_inner_smul_left, real_inner_comm (gradient g x) x,
      inner_gradient_left, hD, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← inner_gradient_left (f := φ), gauss_wave_gradient, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    dsimp only [g]
    ring
  have hj : Integrable (fun x => fderiv ℝ p x x) μ :=
    gauss_integrable_of_growth ((hp.smooth.continuous_fderiv one_ne_zero).clm_apply
      continuous_id).aestronglyMeasurable 1 hK (fun x => by
        rw [pow_one]
        exact ((fderiv ℝ p x).le_opNorm x).trans
          (mul_le_mul (h₁ x) (by linarith) (norm_nonneg _) hK))
  have hi : Integrable (fun x => (‖x‖ ^ 2 - d) * p x) μ := by
    have hd : 0 ≤ d := by dsimp only [d]; positivity
    refine gauss_integrable_of_growth (((continuous_norm.pow 2).sub continuous_const).mul
      hp.smooth.continuous).aestronglyMeasurable 2
      (C := (1 + d) * K) (by positivity) ?_
    intro x
    rw [norm_mul]
    have hb : ‖‖x‖ ^ 2 - d‖ ≤ (1 + d) * (1 + ‖x‖) ^ 2 := by
      have HH := norm_sub_le (‖x‖ ^ 2) d
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hd] at HH
      have h₁' := mul_nonneg hd (sq_nonneg (‖x‖))
      have h₂' := mul_nonneg (by positivity : 0 ≤ 1 + d) (norm_nonneg x)
      nlinarith only [HH, h₁', h₂']
    exact (mul_le_mul hb (h₀ x) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  unfold gaussOscillatorForm
  simp only [one_pow, one_mul, sub_zero]
  change (∫ x, inner ℝ (gradient φ x) (gradient g x) + (‖x‖ ^ 2 / 4 - d / 2) * φ x * g x) = 0
  simp_rw [he]
  rw [← gauss_wave_integral]
  change (∫ x, (1 / 2 : ℝ) * ((‖x‖ ^ 2 - d) * p x - fderiv ℝ p x x) ∂μ) = 0
  rw [integral_const_mul, integral_sub hi hj, H, sub_self, mul_zero]

/-- The weighted energy of the Gaussian wave is one half its weighted
second moment. -/
public theorem gauss_weighted_wave_energy (M : E → ℝ) :
    gaussOscillatorEnergy M (gaussWave E) =
      (1 / 2 : ℝ) * ∫ x, M x ^ 2 * ‖x‖ ^ 2 ∂stdGaussian E := by
  rw [← integral_const_mul, gauss_wave_integral]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [gauss_wave_gradient, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private theorem gauss_mixed_residual_bound {M A g : E → ℝ}
    (hM : Continuous M) (hA : Continuous A) (hg : GaussFormTest g)
    (hM₀ : ∀ x, 0 ≤ M x) {H R₀ R₁ : ℝ} (hMb : ∀ x, ‖M x‖ ≤ H) (hAb : ∀ x, ‖A x‖ ≤ H)
    (h₀ : (∫ x, M x ^ 2 * |A x| * gaussWave E x ^ 2) ≤ R₀)
    (h₁ : (∫ x, M x ^ 2 * |A x| * g x ^ 2) ≤ R₁) :
    Integrable (fun x => M x ^ 2 * A x * gaussWave E x * g x) ∧
      |∫ x, M x ^ 2 * A x * gaussWave E x * g x| ≤ Real.sqrt R₀ * Real.sqrt R₁ := by
  let φ := gaussWave E
  let f (x : E) := M x * Real.sqrt |A x| * φ x
  let j (x : E) := M x * Real.sqrt |A x| * |g x|
  have hf : Continuous f := (hM.mul hA.abs.sqrt).mul gauss_wave_smooth.continuous
  have hj : Continuous j := (hM.mul hA.abs.sqrt).mul hg.smooth.continuous.abs
  have hf₀ (x : E) : 0 ≤ f x := mul_nonneg (mul_nonneg (hM₀ x) (Real.sqrt_nonneg _))
    (gauss_wave_pos x).le
  have hj₀ (x : E) : 0 ≤ j x := mul_nonneg (mul_nonneg (hM₀ x) (Real.sqrt_nonneg _)) (abs_nonneg _)
  have hfi (q : E → ℝ) (hq : GaussFormTest q) :
      Integrable (fun x => M x ^ 2 * |A x| * q x ^ 2) :=
    (gauss_bounded_mul_integrable hA.abs (fun x => by simpa using hAb x)
      (gauss_weighted_energy_integrable hM hMb hq).1).congr (ae_of_all _ fun x => by ring)
  have he (x : E) : f x ^ 2 = M x ^ 2 * |A x| * φ x ^ 2 := by
    dsimp only [f]
    rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have he' (x : E) : j x ^ 2 = M x ^ 2 * |A x| * g x ^ 2 := by
    dsimp only [j]
    rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
  have hi₀ : Integrable (fun x => f x ^ 2) := by simp_rw [he]; exact hfi φ gauss_ground_form_test
  have hi₁ : Integrable (fun x => j x ^ 2) := by simp_rw [he']; exact hfi g hg
  have h := gauss_cauchy hf.aestronglyMeasurable hj.aestronglyMeasurable hf₀ hj₀ hi₀ hi₁
  have hNorm (x : E) : ‖M x ^ 2 * A x * φ x * g x‖ = f x * j x := by
    simp only [f, j, norm_mul, Real.norm_of_nonneg (sq_nonneg (M x)),
      Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ φ x from (gauss_wave_pos x).le)]
    have h := Real.sq_sqrt (abs_nonneg (A x))
    calc
      _ = M x ^ 2 * (Real.sqrt |A x|) ^ 2 * φ x * |g x| := by rw [h]
      _ = _ := by ring
  have hInt : Integrable (fun x => M x ^ 2 * A x * φ x * g x) :=
    h.1.mono' ((((hM.pow 2).mul hA).mul gauss_wave_smooth.continuous).mul
      hg.smooth.continuous).aestronglyMeasurable (ae_of_all _ fun x => (hNorm x).le)
  refine ⟨hInt, ?_⟩
  have h' := norm_integral_le_integral_norm (μ := (volume : Measure E)) (f := fun x => M x ^ 2 * A x * φ x * g x)
  simp_rw [hNorm, Real.norm_eq_abs] at h'
  refine h'.trans (h.2.trans ?_)
  simp_rw [he, he']
  exact mul_le_mul (Real.sqrt_le_sqrt h₀) (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The absolute mixed form is bounded by the mass-defect moment and
the two diagonal absolute residual bounds. -/
public theorem gauss_oscillator_mixed {M A p : E → ℝ} {H B R D₀ u : ℝ}
    (hM : Continuous M) (hMb : ∀ x, ‖M x‖ ≤ H) (hM₀ : ∀ x, 1 ≤ M x)
    (hA : Continuous A) (hAb : ∀ x, ‖A x‖ ≤ H) (hp : GaussBoundedTest p)
    (hd : 1 ≤ (Module.finrank ℝ E : ℝ) / 2) (hB : 0 ≤ B)
    (hR : 0 ≤ R) (_hD₀ : 0 ≤ D₀) (hu : 0 ≤ u)
    (hi : Integrable (fun x => (M x ^ 2 - 1) ^ 2 * (1 + ‖x‖) ^ 4) (stdGaussian E))
    (hb : (∫ x, (M x ^ 2 - 1) ^ 2 * (1 + ‖x‖) ^ 4 ∂stdGaussian E) ≤ B * u ^ 2)
    (hφ : (∫ x, M x ^ 2 * |A x| * gaussWave E x ^ 2) ≤ R * u * D₀)
    (hg : let g (x : E) := gaussWave E x * p x
          (∫ x, M x ^ 2 * |A x| * g x ^ 2) ≤ R * u * gaussOscillatorEnergy M g) :
    let g (x : E) := gaussWave E x * p x
    let d := (Module.finrank ℝ E : ℝ) / 2
    |gaussOscillatorForm M A (gaussWave E) g| ≤
      (Real.sqrt B * Real.sqrt (2 + 2 * (1 + d) ^ 2) + R * Real.sqrt D₀) *
        u * Real.sqrt (gaussOscillatorEnergy M g) := by
  dsimp only
  let φ := gaussWave E
  let g (x : E) := φ x * p x
  let d := (Module.finrank ℝ E : ℝ) / 2
  let D := gaussOscillatorEnergy M g
  let J := ∫ x, g x ^ 2
  let L := ∫ x, ‖fderiv ℝ g x‖ ^ 2
  let A₁ (x : E) := (M x ^ 2 - 1) * φ x * (1 + ‖x‖) ^ 2
  let G (x : E) := ‖fderiv ℝ g x‖ + (1 + d) * |g x|
  let F (x : E) := inner ℝ (gradient φ x) (gradient g x) +
    (‖x‖ ^ 2 / 4 - d) * φ x * g x
  have hφc : Continuous φ := gauss_wave_smooth.continuous
  have hgt := hp.form_test
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hM₂ (x : E) : 0 ≤ M x ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ (hM₀ x))
  have hA₁ (x : E) : 0 ≤ A₁ x := mul_nonneg (mul_nonneg (hM₂ x) (gauss_wave_pos x).le) (sq_nonneg _)
  have hG (x : E) : 0 ≤ G x := by dsimp only [G]; positivity
  have hAc : Continuous A₁ := (((hM.pow 2).sub continuous_const).mul hφc).mul
    ((continuous_const.add continuous_norm).pow 2)
  have hGc : Continuous G := ((hgt.smooth.continuous_fderiv one_ne_zero).norm).add
    (continuous_const.mul hgt.smooth.continuous.abs)
  have hFc : Continuous F :=
    ((KPZ.gauss_gradient_continuous ((contDiff_infty.mp gauss_wave_smooth) 1)).inner
      (KPZ.gauss_gradient_continuous hgt.smooth)).add
      ((((continuous_norm.pow 2).div_const 4).sub continuous_const).mul hφc |>.mul hgt.smooth.continuous)
  have he (x : E) : A₁ x ^ 2 = φ x ^ 2 * ((M x ^ 2 - 1) ^ 2 * (1 + ‖x‖) ^ 4) := by
    dsimp only [A₁]
    ring
  have hAi : Integrable (fun x => A₁ x ^ 2) := by simp_rw [he]; exact KPZ.gauss_weight_integrable hi
  have hAb' : (∫ x, A₁ x ^ 2) ≤ B * u ^ 2 := by simp_rw [he]; rwa [← gauss_wave_integral]
  have hGb (x : E) : G x ^ 2 ≤ 2 * ‖fderiv ℝ g x‖ ^ 2 + (2 * (1 + d) ^ 2) * g x ^ 2 := by
    dsimp only [G]
    nlinarith only [sq_nonneg (‖fderiv ℝ g x‖ - (1 + d) * |g x|), sq_abs (g x)]
  have hGi : Integrable (fun x => G x ^ 2) :=
    (gauss_dominated_integral (hGc.pow 2).aestronglyMeasurable
      ((hgt.deriv.const_mul 2).add (hgt.value.const_mul (2 * (1 + d) ^ 2)))
      (fun _ => sq_nonneg _) hGb).1
  have hJ : J ≤ D := (gauss_free_mass hp hd).trans
    (gauss_oscillator_energy_mono hM hMb hM₀ hgt)
  have hL : L ≤ D := by
    apply integral_mono hgt.deriv (gauss_weighted_energy_integrable hM hMb hgt).2.2
    intro x
    change ‖fderiv ℝ g x‖ ^ 2 ≤ M x ^ 2 * (‖gradient g x‖ ^ 2 + ‖x‖ ^ 2 / 4 * g x ^ 2)
    rw [← gauss_gradient_norm]
    exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (hM₀ x))).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  have hD : 0 ≤ D := (integral_nonneg fun _ => sq_nonneg _).trans hJ
  have hGI : (∫ x, G x ^ 2) ≤ (2 + 2 * (1 + d) ^ 2) * D := by
    have H := integral_mono hGi ((hgt.deriv.const_mul 2).add
      (hgt.value.const_mul (2 * (1 + d) ^ 2))) hGb
    change (∫ x, G x ^ 2) ≤ ∫ x, 2 * ‖fderiv ℝ g x‖ ^ 2 + (2 * (1 + d) ^ 2) * g x ^ 2 at H
    rw [integral_add (hgt.deriv.const_mul 2) (hgt.value.const_mul (2 * (1 + d) ^ 2)),
      integral_const_mul, integral_const_mul] at H
    exact H.trans ((add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
      (mul_le_mul_of_nonneg_left hJ (by positivity))).trans_eq (by ring))
  have hGF (x : E) : ‖(M x ^ 2 - 1) * F x‖ ≤ A₁ x * G x := by
    have Hφ : ‖gradient φ x‖ = φ x * ‖x‖ / 2 := by
      rw [gauss_wave_gradient, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_nonneg (gauss_wave_pos x).le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hP : ‖‖x‖ ^ 2 / 4 - d‖ ≤ (1 + d) * (1 + ‖x‖) ^ 2 := by
      have H := norm_sub_le (‖x‖ ^ 2 / 4) d
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg ‖x‖) (by norm_num)), Real.norm_of_nonneg hd₀] at H
      have h₁ : ‖x‖ ^ 2 / 4 ≤ (1 + ‖x‖) ^ 2 := by
        nlinarith only [norm_nonneg x, sq_nonneg ‖x‖]
      have h₂ : (1 : ℝ) ≤ (1 + ‖x‖) ^ 2 := by
        nlinarith only [norm_nonneg x, sq_nonneg ‖x‖]
      refine H.trans ((add_le_add h₁ (le_mul_of_one_le_right hd₀ h₂)).trans_eq (by ring))
    have hφ₀ : 0 ≤ φ x := (gauss_wave_pos x).le
    have hi := norm_inner_le_norm (𝕜 := ℝ) (gradient φ x) (gradient g x)
    rw [Hφ, gauss_gradient_norm] at hi
    have hi' : ‖x‖ / 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith only [norm_nonneg x, sq_nonneg ‖x‖]
    have hP' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP hφ₀) (abs_nonneg (g x))
    have hj := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' hφ₀)
      (norm_nonneg (fderiv ℝ g x))
    rw [norm_mul, Real.norm_of_nonneg (hM₂ x)]
    rw [show A₁ x * G x = (M x ^ 2 - 1) * (φ x * (1 + ‖x‖) ^ 2 * G x) by
      dsimp only [A₁]; ring]
    apply mul_le_mul_of_nonneg_left _ (hM₂ x)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hφ₀, Real.norm_eq_abs (g x)]
    dsimp only [G]
    linarith only [hi, hj, hP']
  have hCS := gauss_cauchy hAc.aestronglyMeasurable hGc.aestronglyMeasurable hA₁ hG hAi hGi
  have hFint := hCS.1.mono' (((hM.pow 2).sub continuous_const).mul hFc).aestronglyMeasurable
    (ae_of_all _ hGF)
  have hFbound : |∫ x, (M x ^ 2 - 1) * F x| ≤
      (Real.sqrt B * Real.sqrt (2 + 2 * (1 + d) ^ 2)) * u * Real.sqrt D := by
    have H := norm_integral_le_integral_norm (μ := (volume : Measure E)) (f := fun x => (M x ^ 2 - 1) * F x)
    rw [Real.norm_eq_abs] at H
    refine H.trans ((integral_mono hFint.norm hCS.1 hGF).trans (hCS.2.trans ?_))
    have HH := mul_le_mul (Real.sqrt_le_sqrt hAb') (Real.sqrt_le_sqrt hGI)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine HH.trans_eq ?_
    rw [Real.sqrt_mul hB, Real.sqrt_sq hu, Real.sqrt_mul (by positivity : 0 ≤ 2 + 2 * (1 + d) ^ 2)]
    ring
  have hAres := gauss_mixed_residual_bound hM hA hgt (fun x => zero_le_one.trans (hM₀ x))
    hMb hAb hφ hg
  have hAres' : |∫ x, M x ^ 2 * A x * φ x * g x| ≤ (R * Real.sqrt D₀) * u * Real.sqrt D := by
    refine hAres.2.trans_eq ?_
    change Real.sqrt (R * u * D₀) * Real.sqrt (R * u * D) = _
    rw [Real.sqrt_mul (mul_nonneg hR hu), Real.sqrt_mul (mul_nonneg hR hu)]
    have HH := Real.sq_sqrt (mul_nonneg hR hu)
    calc
      _ = Real.sqrt (R * u) ^ 2 * Real.sqrt D₀ * Real.sqrt D := by ring
      _ = _ := by rw [HH]; ring
  have hFree : (∫ x, F x) = 0 := by
    simpa only [gaussOscillatorForm, one_pow, one_mul, sub_zero] using gauss_free_mixed hp
  have hFi : Integrable F := by
    simpa only [one_pow, one_mul, sub_zero] using gauss_oscillator_integrable
      (M := fun _ => 1) (A := fun _ => 0) continuous_const (fun _ => norm_one.le)
      continuous_const (fun _ => by norm_num) gauss_ground_form_test hgt
  have he' : gaussOscillatorForm M A φ g =
      (∫ x, F x + (M x ^ 2 - 1) * F x - M x ^ 2 * A x * φ x * g x) := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [F]
    ring
  change |gaussOscillatorForm M A φ g| ≤ _
  have hi' : Integrable (fun x => (M x ^ 2 - 1) * F x) := hFint
  have hj' : Integrable (fun x => F x + (M x ^ 2 - 1) * F x) := hFi.add hi'
  rw [he', integral_sub hj' hAres.1, integral_add hFi hi', hFree, zero_add]
  exact (abs_sub _ _).trans ((add_le_add hFbound hAres').trans_eq (by ring))

end KPZ
