module

public import Phi44Eps.Proofs.Foundations.RandomDistribution.LocalProcess
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier inversion for compactly supported bounded continuous functions

The trigonometric waves are multiplied by a fixed cutoff. Inverting a Schwartz
transform is then a Bochner integral in the space of continuous functions with
that fixed support.
-/

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction FourierTransform RealInnerProductSpace Topology NNReal SchwartzMap

namespace Phi44Eps.Proofs.RandomDistribution

private noncomputable def phase (p x : Space) : ℝ := 2 * Real.pi * ⟪p, x⟫

private theorem phase_dist {a : ℝ} {x : Space} (hx : ‖x‖ ≤ a) (p q : Space) :
    |phase p x - phase q x| ≤ (2 * Real.pi * max a 0) * dist p q := by
  rw [phase, phase, ← mul_sub, ← inner_sub_left, abs_mul,
    abs_of_nonneg Real.two_pi_pos.le, dist_eq_norm,
    mul_assoc (2 * Real.pi), mul_comm (max a 0)]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm (p - q) x).trans
    (mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) (norm_nonneg _))) Real.two_pi_pos.le

private noncomputable def wave {a : ℝ} (χ : supported a) (h : ℝ → ℝ)
    (hc : Continuous h) (hb : ∀ t, |h t| ≤ 1) (p : Space) : supported a := by
  let f : C(Space, ℝ) :=
    ⟨fun x => χ.val x * h (phase p x), χ.val.continuous.mul (hc.comp (by fun_prop [phase]))⟩
  have hf (x : Space) : ‖f x‖ ≤ ‖χ‖ := by
    change |χ.val x * h (phase p x)| ≤ ‖χ‖
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)).trans
      ((mul_one _).le.trans (χ.val.norm_coe_le_norm x))
  exact ⟨BoundedContinuousFunction.mkOfBound f (2 * ‖χ‖) (fun x y =>
    (dist_le_norm_add_norm _ _).trans (by linarith only [hf x, hf y])),
    fun x hx => by change χ.val x * h (phase p x) = 0; rw [χ.property x hx, zero_mul]⟩

private theorem wave_norm {a : ℝ} (χ : supported a) (h : ℝ → ℝ)
    (hc : Continuous h) (hb : ∀ t, |h t| ≤ 1) (p : Space) :
    ‖wave χ h hc hb p‖ ≤ ‖χ‖ := by
  change ‖(wave χ h hc hb p).val‖ ≤ ‖χ.val‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg χ.val)).2
  intro x
  change |χ.val x * h (phase p x)| ≤ ‖χ‖
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)).trans
    ((mul_one _).le.trans (χ.val.norm_coe_le_norm x))

private theorem wave_continuous {a : ℝ} (χ : supported a) (h : ℝ → ℝ)
    (hc : Continuous h) (hb : ∀ t, |h t| ≤ 1)
    (hl : ∀ s t, |h s - h t| ≤ |s - t|) :
    Continuous (wave χ h hc hb) := by
  let A : ℝ≥0 := ⟨‖χ‖ * (2 * Real.pi * max a 0), by positivity⟩
  apply (LipschitzWith.of_dist_le_mul (K := A) ?_).continuous
  intro p q
  rw [dist_eq_norm (wave χ h hc hb p) (wave χ h hc hb q)]
  change ‖(wave χ h hc hb p - wave χ h hc hb q).val‖ ≤ (A : ℝ) * dist p q
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  change |χ.val x * h (phase p x) - χ.val x * h (phase q x)| ≤ (A : ℝ) * dist p q
  by_cases hx : a < ‖x‖
  · rw [χ.property x hx, zero_mul, zero_mul, sub_zero, abs_zero]
    positivity
  · rw [← mul_sub, abs_mul]
    exact (mul_le_mul (χ.val.norm_coe_le_norm x)
      ((hl _ _).trans (phase_dist (le_of_not_gt hx) p q)) (abs_nonneg _) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm

/-- The real part of a Fourier character multiplied by the cutoff. -/
public noncomputable def cosWave {a : ℝ} (χ : supported a) :
    Space → supported a :=
  wave χ Real.cos Real.continuous_cos Real.abs_cos_le_one

/-- The imaginary part of a Fourier character multiplied by the cutoff. -/
public noncomputable def sinWave {a : ℝ} (χ : supported a) :
    Space → supported a :=
  wave χ Real.sin Real.continuous_sin Real.abs_sin_le_one

public theorem cosWave_continuous {a : ℝ} (χ : supported a) : Continuous (cosWave χ) :=
  wave_continuous χ _ _ _ Real.abs_cos_sub_cos_le

public theorem sinWave_continuous {a : ℝ} (χ : supported a) : Continuous (sinWave χ) :=
  wave_continuous χ _ _ _ Real.abs_sin_sub_sin_le

public theorem cosWave_norm {a : ℝ} (χ : supported a) (p : Space) : ‖cosWave χ p‖ ≤ ‖χ‖ :=
  wave_norm χ _ _ _ p

public theorem sinWave_norm {a : ℝ} (χ : supported a) (p : Space) : ‖sinWave χ p‖ ≤ ‖χ‖ :=
  wave_norm χ _ _ _ p

private noncomputable def supportedEval {a : ℝ} (x : Space) : supported a →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp (supported a).subtypeL

private theorem supported_closed (a : ℝ) :
    IsClosed (supported a : Set (Space →ᵇ ℝ)) := by
  have h : (supported a : Set (Space →ᵇ ℝ)) =
      ⋂ (x : Space) (_ : a < ‖x‖), {f | f x = 0} := by
    ext f
    simp [supported]
  rw [h]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (BoundedContinuousFunction.evalCLM ℝ x).continuous continuous_const

public theorem supported_complete (a : ℝ) : CompleteSpace (supported a) :=
  (supported_closed a).completeSpace_coe

/-- The Fourier transform of the complexification of a real Schwartz function. -/
@[expose] public noncomputable def spectrum : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℂ) :=
  (FourierTransform.fourierCLM ℝ 𝓢(Space, ℂ)).comp
    (SchwartzMap.postcompCLM Complex.ofRealCLM)

@[reducible] public noncomputable instance instRandomDistributionSupportedNormedSpace
    (a : ℝ) : NormedSpace ℝ (supported a) := Submodule.normedSpace (supported a)

@[reducible] public noncomputable instance instRandomDistributionSupportedContinuousENorm
    (a : ℝ) : ContinuousENorm (supported a) :=
  @SeminormedAddGroup.toContinuousENorm (supported a) inferInstance

private theorem real_inversion (f : 𝓢(Space, ℝ)) (x : Space) :
    (∫ p, (spectrum f p).re * Real.cos (phase p x) -
      (spectrum f p).im * Real.sin (phase p x)) = f x := by
  let fc := spectrum f
  have hf : (𝓕⁻ fc) x = (f x : ℂ) := by
    change (𝓕⁻ (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM f))) x = _
    rw [FourierTransform.fourierInv_fourier_eq]
    rfl
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hf
  let E (p : Space) : ℂ := Complex.exp ((phase p x : ℂ) * Complex.I)
  have hi : Integrable (fun p => E p • fc p) := by
    refine fc.integrable.norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hE : Continuous E := by
        dsimp [E, phase]
        fun_prop
      exact (hE.smul fc.continuous).aestronglyMeasurable
    · simp [E, Complex.norm_exp]
  have hr := congrArg Complex.re hf
  change Complex.reCLM (∫ p, E p • fc p) = (f x : ℂ).re at hr
  rw [← Complex.reCLM.integral_comp_comm hi] at hr
  calc
    _ = ∫ p, (E p • fc p).re := by
      apply integral_congr_ae (ae_of_all _ fun p => ?_)
      change (fc p).re * Real.cos (phase p x) - (fc p).im * Real.sin (phase p x) = _
      simp only [E, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.exp_re,
        Complex.exp_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, sub_zero, add_zero, Real.exp_zero, one_mul]
      rw [mul_comm (fc p).re, mul_comm (fc p).im]
    _ = _ := hr

private theorem wave_integrable {a : ℝ} (W : Space → supported a) (hW : Continuous W)
    (B : ℝ) (hb : ∀ p, ‖W p‖ ≤ B) (b : Space → ℝ) (hc : Continuous b)
    (hi : Integrable b) : Integrable (fun p => b p • W p) := by
  refine (hi.norm.mul_const B).mono' (f := fun p => b p • W p)
    (hc.smul hW).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb p) (norm_nonneg (b p))

private theorem supported_integral_eval {a : ℝ} (H : Space → supported a)
    (hH : Integrable H) (x : Space) :
    (∫ p, H p).val x = ∫ p, (H p).val x := by
  have instFourierSupportedComplete : CompleteSpace (supported a) := supported_complete a
  exact (ContinuousLinearMap.integral_comp_comm (E := supported a) (Fₗ := ℝ)
    (𝕜 := ℝ) (supportedEval (a := a) x) hH).symm

private theorem supported_integrable_eval {a : ℝ} (H : Space → supported a)
    (hH : Integrable H) (x : Space) : Integrable (fun p => (H p).val x) :=
  ContinuousLinearMap.integrable_comp (H := supported a) (E := ℝ)
    (supportedEval (a := a) x) hH

private theorem combine_waves {a : ℝ} (χ : supported a) (f : 𝓢(Space, ℝ)) (x : Space)
    (hC : Integrable (fun p => (spectrum f p).re • cosWave χ p))
    (hS : Integrable (fun p => (spectrum f p).im • sinWave χ p)) :
    (∫ p, ((spectrum f p).re • cosWave χ p).val x) -
      (∫ p, ((spectrum f p).im • sinWave χ p).val x) = χ.val x * f x := by
  have hc := supported_integrable_eval _ hC x
  have hs := supported_integrable_eval _ hS x
  calc
    _ = ∫ p, (((spectrum f p).re • cosWave χ p).val x -
        ((spectrum f p).im • sinWave χ p).val x) := (integral_sub hc hs).symm
    _ = ∫ p, χ.val x * ((spectrum f p).re * Real.cos (phase p x) -
        (spectrum f p).im * Real.sin (phase p x)) := by
      apply integral_congr_ae (ae_of_all _ fun p => ?_)
      change (spectrum f p).re * (χ.val x * Real.cos (phase p x)) -
        (spectrum f p).im * (χ.val x * Real.sin (phase p x)) = _
      ring
    _ = _ := by rw [integral_const_mul, real_inversion]

/-- Fourier inversion after multiplication by the cutoff on the spatial side. -/
public theorem local_inversion {a : ℝ} (χ : supported a) (f : 𝓢(Space, ℝ)) :
    let fc := spectrum f
    let Hc := fun p => (fc p).re • cosWave χ p
    let Hs := fun p => (fc p).im • sinWave χ p
    Integrable Hc ∧ Integrable Hs ∧
      ∀ x, (∫ p, Hc p).val x - (∫ p, Hs p).val x = χ.val x * f x := by
  let fc := spectrum f
  let Hc := fun p => (fc p).re • cosWave χ p
  let Hs := fun p => (fc p).im • sinWave χ p
  have hC : Integrable Hc := wave_integrable _ (cosWave_continuous χ) _
    (cosWave_norm χ) _ (Complex.continuous_re.comp fc.continuous)
    (Complex.reCLM.integrable_comp fc.integrable)
  have hS : Integrable Hs := wave_integrable _ (sinWave_continuous χ) _
    (sinWave_norm χ) _ (Complex.continuous_im.comp fc.continuous)
    (Complex.imCLM.integrable_comp fc.integrable)
  refine ⟨hC, hS, ?_⟩
  intro x
  exact (congrArg₂ (· - ·) (supported_integral_eval Hc hC x)
    (supported_integral_eval Hs hS x)).trans (combine_waves χ f x hC hS)

end Phi44Eps.Proofs.RandomDistribution
