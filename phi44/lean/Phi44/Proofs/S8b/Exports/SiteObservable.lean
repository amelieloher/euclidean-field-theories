module

public import Phi44.Proofs.S8b.Exports.PosteriorDerivatives
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.Wave
import Phi44.Proofs.S8b.Exports.Posterior

/-! The sitewise conditional observables of paper lines 2656 and 2668. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ContDiff

variable {N : ℕ} [NeZero N]

private theorem siteTerm_deriv (j y : TorusSite N) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (φ : TorusField N) (xs : Fin 3 → TorusSite N) :
    derivEntryC 3 (fun ψ => waveCoeff j y * (f (ψ y) : ℂ)) φ xs =
      if ∀ i, xs i = y then waveCoeff j y * ((iteratedDeriv 3 f (φ y) : ℝ) : ℂ) else 0 := by
  let L : TorusField N →L[ℝ] ℝ := ContinuousLinearMap.proj y
  let E : ℝ →L[ℝ] ℂ := waveCoeff j y • Complex.ofRealCLM
  have he : (fun ψ : TorusField N => waveCoeff j y * (f (ψ y) : ℂ)) = E ∘ (f ∘ L) :=
    funext fun _ => rfl
  unfold derivEntryC
  rw [he, E.iteratedFDeriv_comp_left (hf.comp L.contDiff).contDiffAt (by simp),
    L.iteratedFDeriv_comp_right hf φ (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, L,
    ContinuousLinearMap.proj_apply, Pi.single_apply]
  split_ifs with h
  · simp only [h, ite_true]
    rfl
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hm : (fun i => if y = xs i then (1 : ℝ) else 0) i = 0 := ite_eq_right (Ne.symm hi)
    rw [ContinuousMultilinearMap.map_coord_zero _ i hm, map_zero]

omit [NeZero N] in
private theorem abs_waveCoeff (j y : TorusSite N) :
    ‖waveCoeff j y‖ = ((N : ℝ) ^ 2)⁻¹ := by
  simp only [waveCoeff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv,
    norm_pow, Complex.norm_natCast]

/-- A wave of a smooth odd site function has the weighted third-derivative
bound whenever that site function has the corresponding scalar estimate. -/
public theorem exports_site_wave_isOddObservable (j : TorusSite N) {f : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hf : ContDiff ℝ ∞ f) (ho : Function.Odd f)
    (hD : ∀ u, |iteratedDeriv 3 f u| ≤ K * Real.exp |u|) (r : ℝ) :
    IsOddObservable j r 1 K (fun φ => wave j (fun x => f (φ x))) := by
  have hterm (x : TorusSite N) : ContDiff ℝ ∞
      (fun φ : TorusField N => waveCoeff j x * (f (φ x) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hf.comp (contDiff_apply ℝ ℝ x)))
  refine ⟨ContDiff.sum (fun x _ => hterm x), ?_, ?_, ?_⟩
  · intro φ
    have hh (x : TorusSite N) : f (-(φ x)) = -f (φ x) := ho (φ x)
    simp only [wave, Pi.neg_apply, hh, Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]
  · intro y φ
    exact exports_wave_translate j y (fun x => f (φ x))
  · intro φ xs
    have he (φ : TorusField N) : (1 : ℝ) • φ = φ := one_smul ℝ φ
    rw [he]
    change ‖iteratedFDeriv ℝ 3 (fun ψ => ∑ x, waveCoeff j x * (f (ψ x) : ℂ)) φ
      (fun i => Pi.single (xs i) 1)‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply (fun x _ => ((hterm x).of_le (by simp)).contDiffAt)]
    let a (x : TorusSite N) := Real.exp (-r * ∑ i, torusDist x (xs i))
    let S (x : TorusSite N) := ∑ u, Real.exp (-r * torusDist x u + |φ u|)
    have henv : envGrowth r 1 xs φ = ∑ x, a x * S x := by
      simp only [envGrowth, a, S, Pi.one_apply, one_mul]
    rw [henv, Finset.mul_sum, sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    change ‖derivEntryC 3 (fun ψ => waveCoeff j x * (f (ψ x) : ℂ)) φ xs‖ ≤ _
    rw [siteTerm_deriv j x hf]
    split_ifs with hx
    · have hself : torusDist x x = 0 := by simp [torusDist, cdist]
      have hax : a x = 1 := by simp only [a, hx, hself, Finset.sum_const_zero, mul_zero, Real.exp_zero]
      have hS : Real.exp |φ x| ≤ S x := by
        have h := Finset.single_le_sum (f := fun u => Real.exp (-r * torusDist x u + |φ u|))
          (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ x)
        simpa only [hself, mul_zero, zero_add] using h
      rw [hax, one_mul, norm_mul, abs_waveCoeff, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ ((N : ℝ) ^ 2)⁻¹ * (K * Real.exp |φ x|) :=
          mul_le_mul_of_nonneg_left (hD (φ x)) (by positivity)
        _ = K * ((N : ℝ) ^ 2)⁻¹ * Real.exp |φ x| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_nonneg _)
        (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _))

/-- The level-zero wave prediction obeys the required nonlinear estimate
with a coefficient of order the bare coupling (paper line 2668). -/
public theorem exports_predict_zero_isOddObservable (hs : FirstObservationPosterior.site.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b Q M : ℕ) [NeZero b] [NeZero Q], ∀ mass ≥ -60, ∀ g > (0 : ℝ),
      ∀ (p : TorusSite (levelSide Q b M 0)) (r : ℝ),
      IsOddObservable p r (1 : ℝ) (C * g) (predict b Q M mass g (wave p) 0) := by
  obtain ⟨C, hC, hD⟩ := exports_site_posterior_mean_third_bound
  refine ⟨C, hC, ?_⟩
  intro b Q M _ _ mass hm g hg p r
  let f (u : ℝ) := ∫ s : ℝ, s ∂singleSiteFirstPosterior mass g u
  have h1 (u : ℝ) : Integrable (fun s : ℝ => s) (singleSiteFirstPosterior mass g u) := by
    simpa only [pow_one] using exports_site_posterior_power_integrable (mass := mass) (u := u) hg 1
  have hp : predict b Q M mass g (wave p) 0 = fun φ => wave p (fun x => f (φ x)) := by
    funext φ
    change spinCondExp _ mass g (fun ψ => ∑ x, waveCoeff p x * (ψ x : ℂ)) φ = _
    rw [exports_spinCondExp_sum hs hg φ (fun x s => waveCoeff p x * (s : ℂ))
      (fun x => (Complex.continuous_ofReal.const_mul (waveCoeff p x)).stronglyMeasurable)
      (fun x => (h1 (φ x)).ofReal.const_mul _)]
    unfold wave
    exact Finset.sum_congr rfl fun x _ => by rw [integral_const_mul, integral_complex_ofReal]
  have hf : ContDiff ℝ ∞ f := by
    simpa only [pow_one] using exports_site_posterior_moment_contDiff hm hg.le 1
  have ho : Function.Odd f := by
    simpa only [pow_one] using exports_site_posterior_odd_moment mass g (by decide : Odd 1)
  rw [hp]
  exact exports_site_wave_isOddObservable p (mul_nonneg hC.le hg.le) hf ho (hD mass hm g hg) r

end Phi44.Proofs
