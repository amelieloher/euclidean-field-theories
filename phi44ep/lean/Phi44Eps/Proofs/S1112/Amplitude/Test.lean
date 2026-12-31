module

public import Phi44Eps.Defs.P1a.Scaling
public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Phi44Eps.Proofs.S1112.Covariance.Radial
import Phi44Eps.Proofs.S1112.CovarianceFlow.Signed
import Phi44Eps.Proofs.S1112.CovarianceFlow.Weak

/-!
# The test function of the proof of e.thm.D

Paper `paper/phi44eps.tex`, lines 4587–4600: a smooth, even function `ψ ≥ 0` with compact support, `ψ ≠ 0`, as an integral of cosines with a bounded weight that has two moments. The integral of `ψ` against a signed measure is then an
integral of its transform.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology ContDiff FourierTransform SchwartzMap

namespace Phi44Eps.Proofs.SmallEps

open CovFlow

/-- The test function `ψ` with its cosine representation. -/
structure TestPair (ψ h : Space → ℝ) : Prop where
  isCc : IsCc ψ
  nonneg : ∀ x, 0 ≤ ψ x
  pos : ∀ x, ‖x‖ < 1 → 0 < ψ x
  continuous : Continuous h
  bounded : ∃ M : ℝ, ∀ ξ, |h ξ| ≤ M
  integrable : Integrable h
  moment : Integrable fun ξ : Space => ‖ξ‖ ^ 2 * |h ξ|
  eq : ∀ x, ψ x = ∫ ξ : Space, h ξ * Real.cos ⟪(2 * Real.pi) • ξ, x⟫

private theorem re_wave (θ : ℝ) (z : ℂ) : (Complex.exp (θ * Complex.I) • z).re = Real.cos θ * z.re - Real.sin θ * z.im := by
  rw [smul_eq_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem exists_testPair : ∃ ψ h : Space → ℝ, TestPair ψ h := by
  let f : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  have hc : HasCompactSupport fun x : Space => ((f x : ℝ) : ℂ) := f.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ fun x : Space => ((f x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp f.contDiff
  let φ : 𝓢(Space, ℂ) := hc.toSchwartzMap hd
  let g : 𝓢(Space, ℂ) := 𝓕 φ
  have hinv (x : Space) : ((f x : ℝ) : ℂ) = ∫ ξ : Space, Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) • g ξ := by
    have h1 := congrFun (φ.continuous.fourierInv_fourier_eq φ.integrable (𝓕 φ).integrable) x
    rw [Real.fourierInv_eq'] at h1
    exact h1.symm
  have hm (x : Space) : Continuous fun ξ : Space => Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) := by fun_prop
  have hi (x : Space) : Integrable fun ξ : Space => Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) • g ξ :=
    g.integrable.bdd_mul (c := 1) (hm x).aestronglyMeasurable (.of_forall fun ξ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hre (x : Space) : f x = ∫ ξ : Space, (Real.cos (2 * Real.pi * ⟪ξ, x⟫) * (g ξ).re - Real.sin (2 * Real.pi * ⟪ξ, x⟫) * (g ξ).im) := by
    have h1 := integral_re (hi x)
    simp only [RCLike.re_to_complex, re_wave] at h1
    rw [h1, ← hinv x, Complex.ofReal_re]
  have hri (x : Space) : Integrable fun ξ : Space => Real.cos (2 * Real.pi * ⟪ξ, x⟫) * (g ξ).re - Real.sin (2 * Real.pi * ⟪ξ, x⟫) * (g ξ).im := by
    have h1 := (hi x).re
    simpa only [RCLike.re_to_complex, re_wave] using h1
  have hle (ξ : Space) : |(g ξ).re| ≤ ‖g ξ‖ := Complex.abs_re_le_norm _
  have hgc : Continuous fun ξ : Space => (g ξ).re := Complex.continuous_re.comp g.continuous
  refine ⟨f, fun ξ => (g ξ).re, ⟨⟨f.continuous, f.hasCompactSupport⟩, fun x => f.nonneg, fun x hx => f.pos_of_mem_ball ?_, hgc, ?_, g.integrable.re, ?_, fun x => ?_⟩⟩
  · rw [mem_ball_zero_iff]
    exact hx.trans one_lt_two
  · obtain ⟨M, hM⟩ := g.decay 0 0
    exact ⟨M, fun ξ => (hle ξ).trans (by simpa using hM.2 ξ)⟩
  · refine (g.integrable_pow_mul volume 2).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hle ξ) (by positivity)
  · have h1 := congrArg₂ (· + ·) (hre x) ((f.neg x).symm.trans (hre (-x)))
    rw [← integral_add (hri x) (hri (-x))] at h1
    have e (ξ : Space) : Real.cos (2 * Real.pi * ⟪ξ, x⟫) * (g ξ).re - Real.sin (2 * Real.pi * ⟪ξ, x⟫) * (g ξ).im + (Real.cos (2 * Real.pi * ⟪ξ, -x⟫) * (g ξ).re - Real.sin (2 * Real.pi * ⟪ξ, -x⟫) * (g ξ).im) =
        2 * ((g ξ).re * Real.cos ⟪(2 * Real.pi) • ξ, x⟫) := by
      rw [inner_neg_right, mul_neg, Real.cos_neg, Real.sin_neg, real_inner_smul_left]
      ring
    simp only [e, integral_const_mul] at h1
    linarith

variable {ψ h : Space → ℝ}

/-- The integral of the test function against a signed measure. -/
theorem TestPair.vintegral (T : TestPair ψ h) (μ : SignedMeasure Space) : ∫ᵛ x, ψ x ∂•μ = ∫ ξ : Space, h ξ * signedFourier μ ((2 * Real.pi) • ξ) := by
  have := finite_variation μ
  have hi : Integrable (fun p : Space × Space => h p.2 * Real.cos ⟪(2 * Real.pi) • p.2, p.1⟫) (μ.variation.prod volume) :=
    (T.integrable.comp_snd μ.variation).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)
  simp only [T.eq]
  rw [vintegral_integral_swap μ volume (f := fun x ξ => h ξ * Real.cos ⟪(2 * Real.pi) • ξ, x⟫) hi]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have e1 := VectorMeasure.integral_fun_smul (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) (h ξ) fun x : Space => Real.cos ⟪(2 * Real.pi) • ξ, x⟫
  simpa only [smul_eq_mul, signedFourier] using e1

/-- A bounded function with compact support is integrable against a power `|x|^{-a}`, `a < 3`. -/
theorem integrable_mul_rpow {a : ℝ} (ha : a < 3) (hψ : IsCc ψ) : Integrable fun x : Space => ψ x * ‖x‖ ^ (-a) := by
  obtain ⟨M, -, hM⟩ := isCc_bounded hψ
  obtain ⟨R, -, hR⟩ := hψ.2.isCompact.isBounded.exists_pos_norm_lt
  have h1 : IntegrableOn (fun x : Space => ‖x‖ ^ (-a)) (Metric.ball 0 R) := by
    have := LimitCov.integrableOn_radial (a := 3 - a) (by linarith) R
    rwa [show 3 - a - 3 = -a by ring] at this
  have h2 : IntegrableOn (fun x : Space => ψ x * ‖x‖ ^ (-a)) (Metric.ball 0 R) := h1.bdd_mul hψ.1.aestronglyMeasurable (.of_forall fun x => hM x)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h2
  rw [mem_ball_zero_iff]
  exact hR x (subset_tsupport _ (left_ne_zero_of_mul hx))

/-- A bounded integrable function is integrable against a power `|x|^{-a}`, `0 ≤ a < 3`. -/
theorem TestPair.integrable_mul_rpow (T : TestPair ψ h) {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 3) : Integrable fun ξ : Space => h ξ * ‖ξ‖ ^ (-a) := by
  obtain ⟨M, hM⟩ := T.bounded
  have h1 : IntegrableOn (fun x : Space => ‖x‖ ^ (-a)) (Metric.ball 0 1) := by
    have := LimitCov.integrableOn_radial (a := 3 - a) (by linarith) 1
    rwa [show 3 - a - 3 = -a by ring] at this
  have hm : AEStronglyMeasurable (fun ξ : Space => h ξ * ‖ξ‖ ^ (-a)) volume := T.continuous.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
  have h2 : IntegrableOn (fun ξ : Space => h ξ * ‖ξ‖ ^ (-a)) (Metric.ball 0 1) := h1.bdd_mul T.continuous.aestronglyMeasurable (.of_forall fun x => hM x)
  have h3 : IntegrableOn (fun ξ : Space => h ξ * ‖ξ‖ ^ (-a)) (Metric.ball 0 1)ᶜ := by
    refine T.integrable.norm.integrableOn.mono' hm.restrict ((ae_restrict_iff' Metric.isOpen_ball.measurableSet.compl).2 (.of_forall fun ξ hξ => ?_))
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hξ
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖ξ‖ ^ (-a))]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hξ (by linarith))
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : Space) 1)]
  exact h2.union h3

end Phi44Eps.Proofs.SmallEps
