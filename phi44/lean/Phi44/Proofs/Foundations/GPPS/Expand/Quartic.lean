module

public import Phi44.Statements.Foundations.Fnd.GPPS.Currents
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-! Quartic domination and reference-spin moments for GPPS Proposition 3.1. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GPPSExpand

/-- The negative of the reference-spin potential in phi44.tex, line 2701. -/
@[expose] def logDensity (g lam s : ℝ) : ℝ :=
  -(g / 4) * s ^ 4 - ((8 + lam) / 2) * s ^ 2

/-- Gaussian domination after adding any quadratic tilt to the quartic potential. -/
theorem integrable_quadratic_tilt {g : ℝ} (hg : 0 < g) (lam b : ℝ) :
    Integrable (fun z : ℝ => Real.exp (logDensity g lam z + b * z ^ 2)) := by
  let d := b - (8 + lam) / 2 + 1
  let C := d ^ 2 / g
  have gaussian : Integrable (fun z : ℝ => Real.exp (-(z ^ 2))) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (b := 1) one_pos
  refine (gaussian.const_mul (Real.exp C)).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · unfold logDensity
    exact Continuous.aestronglyMeasurable (by fun_prop)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  have hC : g * C = d ^ 2 := by dsimp [C]; field_simp
  apply le_of_mul_le_mul_left _ hg
  rw [mul_add, mul_add, hC]
  have hd : (g * z ^ 2 / 2 - d) ^ 2 = g ^ 2 * z ^ 4 / 4 - g * z ^ 2 * d + d ^ 2 := by ring
  have hs := sq_nonneg (g * z ^ 2 / 2 - d)
  rw [hd] at hs
  unfold logDensity
  dsimp only [d] at hs ⊢
  nlinarith only [hs]

theorem integrable_single_density {g : ℝ} (hg : 0 < g) (lam : ℝ) :
    Integrable (fun s => Real.exp (logDensity g lam s)) := by
  simpa only [zero_mul, add_zero] using integrable_quadratic_tilt hg lam 0

/-- The two density normalizations agree once the exponential is integrable. -/
theorem normalizedDensity_eq_tilted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NeZero μ] {f : Ω → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => Real.exp (f x)) μ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ)⁻¹ •
      μ.withDensity (fun x => ENNReal.ofReal (Real.exp (f x))) = μ.tilted f := by
  have hp : 0 < ∫ x, Real.exp (f x) ∂μ := integral_exp_pos hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ =>
    (Real.exp_pos _).le), ← withDensity_smul _ (by fun_prop), Measure.tilted]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ENNReal.ofReal_div_of_pos hp, div_eq_mul_inv]

theorem singleLaw_eq_tilted {g : ℝ} (hg : 0 < g) (lam : ℝ) :
    GPPS.singleLaw g lam = volume.tilted (logDensity g lam) := by
  unfold GPPS.singleLaw GPPS.singleWeight
  exact normalizedDensity_eq_tilted (by fun_prop)
    (integrable_single_density hg lam)

theorem singleLaw_probability {g : ℝ} (hg : 0 < g) (lam : ℝ) :
    IsProbabilityMeasure (GPPS.singleLaw g lam) := by
  rw [singleLaw_eq_tilted hg]
  exact isProbabilityMeasure_tilted (integrable_single_density hg lam)

theorem integrable_exp_sq_singleLaw {g : ℝ} (hg : 0 < g) (lam b : ℝ) :
    Integrable (fun s => Real.exp (b * s ^ 2)) (GPPS.singleLaw g lam) := by
  rw [singleLaw_eq_tilted hg, integrable_tilted_iff (integrable_single_density hg lam)]
  simpa only [smul_eq_mul, ← Real.exp_add] using integrable_quadratic_tilt hg lam b

theorem abs_le_exp_sq (s : ℝ) : |s| ≤ Real.exp (s ^ 2) := by
  have h := Real.add_one_le_exp (s ^ 2)
  rw [← sq_abs s] at h ⊢
  nlinarith only [h, sq_nonneg (|s| - 1)]

theorem integrable_single_pow {g : ℝ} (hg : 0 < g) (lam : ℝ) (k : ℕ) :
    Integrable (fun s => s ^ k) (GPPS.singleLaw g lam) := by
  refine (integrable_exp_sq_singleLaw hg lam k).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_exp_sq _) _

theorem singleMoment_odd {g : ℝ} (hg : 0 < g) (lam : ℝ) {k : ℕ} (hk : Odd k) :
    GPPS.singleMoment g lam k = 0 := by
  rw [GPPS.singleMoment, singleLaw_eq_tilted hg, integral_tilted]
  let F : ℝ → ℝ := fun s => (Real.exp (logDensity g lam s) /
    ∫ t, Real.exp (logDensity g lam t)) * s ^ k
  change (∫ s, F s) = 0
  have he (s : ℝ) : logDensity g lam (-s) = logDensity g lam s := by unfold logDensity; ring
  have hF (s : ℝ) : F (-s) = -F s := by
    simp only [F, he, hk.neg_pow, mul_neg]
  have hi := integral_neg_eq_self F (volume : Measure ℝ)
  change (∫ s, F (-s)) = (∫ s, F s) at hi
  simp_rw [hF, integral_neg] at hi
  linarith only [hi]

end Phi44.Proofs.GPPSExpand
