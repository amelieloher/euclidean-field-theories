module

public import Phi44.Proofs.S8b.Exports.SiteObservable
import Phi44.Proofs.S8b.Exports.Posterior
import Mathlib.Probability.Moments.Variance

/-! The two one-site posterior estimates in paper lines 2654–2656. -/

namespace Phi44.Proofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

variable {N : ℕ} [NeZero N]

/-- The conditional cubic force is a smooth odd observable with a uniform
third-derivative envelope. -/
public theorem exports_bare_cubic_conditional_bound (hs : FirstObservationPosterior.site.Stmt) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N], ∀ mass ≥ -60, ∀ g > (0 : ℝ),
      ∀ (p : TorusSite N) (r : ℝ),
        IsOddObservable p r (1 : ℝ) C
          (spinCondExp N mass g (fun ψ => wave p (fun x => ψ x ^ 3))) := by
  obtain ⟨C, hC, hD⟩ := exports_site_posterior_cubic_third_bound
  refine ⟨C, hC, ?_⟩
  intro N _ mass hm g hg p r
  let f (u : ℝ) := ∫ s : ℝ, s ^ 3 ∂singleSiteFirstPosterior mass g u
  have hp : spinCondExp N mass g (fun ψ => wave p (fun x => ψ x ^ 3)) =
      fun φ => wave p (fun x => f (φ x)) := by
    funext φ
    change spinCondExp _ mass g (fun ψ => ∑ x, waveCoeff p x * ((ψ x ^ 3 : ℝ) : ℂ)) φ = _
    have hI (x : TorusSite N) :
        Integrable (fun s : ℝ => s ^ 3) (singleSiteFirstPosterior mass g (φ x)) :=
      exports_site_posterior_power_integrable hg 3
    rw [exports_spinCondExp_sum hs hg φ (fun x s => waveCoeff p x * ((s ^ 3 : ℝ) : ℂ))
      (fun x => (by fun_prop : Continuous (fun s : ℝ => waveCoeff p x * ((s ^ 3 : ℝ) : ℂ))).stronglyMeasurable)
      (fun x => (hI x).ofReal.const_mul _)]
    unfold wave
    exact Finset.sum_congr rfl fun x _ => by rw [integral_const_mul, integral_complex_ofReal]
  rw [hp]
  exact exports_site_wave_isOddObservable p hC.le (exports_site_posterior_moment_contDiff hm hg.le 3)
    (exports_site_posterior_odd_moment mass g (by decide : Odd 3)) (hD mass hm g hg.le) r

private theorem posterior_cubic_memLp {mass g u : ℝ} (hg : 0 < g) :
    MemLp (fun s : ℝ => s ^ 3) 2 (singleSiteFirstPosterior mass g u) := by
  apply (memLp_two_iff_integrable_sq
    ((continuous_id.pow 3).aestronglyMeasurable)).mpr
  simpa only [Pi.pow_apply, id_eq, ← pow_mul] using exports_site_posterior_power_integrable (mass := mass) (u := u) hg 6

omit [NeZero N] in
private theorem squared_waveCoeff (p x : TorusSite N) : ‖waveCoeff p x‖ ^ 2 = ((N : ℝ) ^ 4)⁻¹ := by
  simp only [waveCoeff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I,
    mul_one, inv_pow, ← pow_mul]

/-- For each first observation, the squared fluctuation of the cubic wave
is bounded by the diagonal sum of conditional sixth moments. -/
public theorem exports_bare_cubic_posterior_variance (hs : FirstObservationPosterior.site.Stmt)
    {mass g : ℝ} (hg : 0 < g) (p : TorusSite N) (u : TorusField N) :
    let F (φ : TorusField N) := wave p (fun x => φ x ^ 3)
    let μ := spinConditionalLaw N mass g u
    (∫ φ, ‖F φ - spinCondExp N mass g F u‖ ^ 2 ∂μ) ≤
      ((N : ℝ) ^ 4)⁻¹ * ∑ x, ∫ s : ℝ, s ^ 6 ∂singleSiteFirstPosterior mass g (u x) := by
  intro F μ
  let ν (x : TorusSite N) := singleSiteFirstPosterior mass g (u x)
  let : ∀ x, IsProbabilityMeasure (ν x) := fun x =>
    isProbabilityMeasure_tilted ((hs.1 N mass g hg u x).1)
  have he : μ = Measure.pi ν := exports_spinConditionalLaw_eq_pi mass g u
  let : IsProbabilityMeasure μ := he.symm ▸ inferInstance
  let A (a : TorusSite N → ℝ) (φ : TorusField N) := ∑ x, a x * φ x ^ 3
  have hsite (x : TorusSite N) : MemLp (fun s : ℝ => s ^ 3) 2 (ν x) := posterior_cubic_memLp hg
  have hA (a : TorusSite N → ℝ) : MemLp (A a) 2 μ := by
    rw [he]
    exact memLp_finsetSum _ fun x _ => ((hsite x).const_mul (a x)).comp_measurePreserving
      (measurePreserving_eval _ x)
  have hvar (a : TorusSite N → ℝ) :
      variance (A a) μ = ∑ x, a x ^ 2 * variance (fun s : ℝ => s ^ 3) (ν x) := by
    rw [he, show A a = ∑ x, (fun φ : TorusField N => a x * φ x ^ 3) by
      funext φ
      simp only [A, Finset.sum_apply], variance_sum_pi (fun x => (hsite x).const_mul (a x))]
    exact Finset.sum_congr rfl fun x _ => variance_const_mul _ _ _
  let ar (x : TorusSite N) := (waveCoeff p x).re
  let ai (x : TorusSite N) := (waveCoeff p x).im
  have hr (φ : TorusField N) : (F φ).re = A ar φ := by
    simp only [F, wave, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, A, ar]
  have hi (φ : TorusField N) : (F φ).im = A ai φ := by
    simp only [F, wave, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_add, A, ai]
  have hF : MemLp F 2 μ := by
    have hc : F = fun φ => ((A ar φ : ℝ) : ℂ) + ((A ai φ : ℝ) : ℂ) * Complex.I := by
      funext φ
      rw [← hr, ← hi, Complex.re_add_im]
    rw [hc]
    have hc₁ {G : TorusField N → ℝ} (hG : MemLp G 2 μ) : MemLp (fun φ => (G φ : ℂ)) 2 μ :=
      hG.congr_norm (Complex.continuous_ofReal.comp_aestronglyMeasurable hG.aestronglyMeasurable)
        (ae_of_all _ fun φ => (Complex.norm_real (G φ)).symm)
    exact (hc₁ (hA ar)).add ((hc₁ (hA ai)).mul_const _)
  have hFr : (spinCondExp N mass g F u).re = ∫ φ, A ar φ ∂μ := by
    have h := Complex.reCLM.integral_comp_comm (hF.integrable (by norm_num))
    change (∫ φ, (F φ).re ∂μ) = (spinCondExp N mass g F u).re at h
    simpa only [hr] using h.symm
  have hFi : (spinCondExp N mass g F u).im = ∫ φ, A ai φ ∂μ := by
    have h := Complex.imCLM.integral_comp_comm (hF.integrable (by norm_num))
    change (∫ φ, (F φ).im ∂μ) = (spinCondExp N mass g F u).im at h
    simpa only [hi] using h.symm
  have hpoint (φ : TorusField N) :
      ‖F φ - spinCondExp N mass g F u‖ ^ 2 =
        (A ar φ - ∫ x, A ar x ∂μ) ^ 2 + (A ai φ - ∫ x, A ai x ∂μ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      hr, hi, hFr, hFi]
    ring
  simp_rw [hpoint]
  have hAr : Integrable (fun φ => (A ar φ - ∫ x, A ar x ∂μ) ^ 2) μ :=
    ((hA ar).sub (memLp_const _)).integrable_sq
  have hAi : Integrable (fun φ => (A ai φ - ∫ x, A ai x ∂μ) ^ 2) μ :=
    ((hA ai).sub (memLp_const _)).integrable_sq
  rw [integral_add hAr hAi,
    ← variance_eq_integral (hA ar).aemeasurable, ← variance_eq_integral (hA ai).aemeasurable,
    hvar ar, hvar ai, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hVar (x : TorusSite N) : variance (fun s : ℝ => s ^ 3) (ν x) ≤ ∫ s : ℝ, s ^ 6 ∂ν x := by
    rw [variance_eq_sub (hsite x)]
    simp only [Pi.pow_apply, ← pow_mul]
    exact sub_le_self _ (sq_nonneg _)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← add_mul, show ar x ^ 2 + ai x ^ 2 = ‖waveCoeff p x‖ ^ 2 by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp only [ar, ai]; ring,
    squared_waveCoeff]
  exact mul_le_mul_of_nonneg_left (hVar x) (by positivity)

end Phi44.Proofs
