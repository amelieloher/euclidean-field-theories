module

public import SigmaModel.Statements.Mass.Plane
public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
public import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-! Scalar form pairings and variances for MassPlaneAngleWitness, L6629–L6631. -/

public section

open MeasureTheory ProbabilityTheory SigmaModel.FormCalc
open scoped InnerProductSpace

namespace SigmaModel.MassPlaneWitness

private theorem continuous_ambient {ι : Type*} {n : ℕ} :
    Continuous (ambient : Config ι n → ι → Amb n) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

private theorem scalar_pairing {ι : Type} [Fintype ι] {n : ℕ}
    {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    {F G : (ι → Amb n) → ℝ} (hF : ContDiff ℝ Bg.FiniteGap.SmoothOrder F)
    (hG : ContDiff ℝ Bg.FiniteGap.SmoothOrder G) :
    ⟪funCls μ (fun q => (F (ambient q) : ℂ)),
      funCls μ (fun q => (G (ambient q) : ℂ))⟫_ℂ =
        ((∫ q, F (ambient q) * G (ambient q) ∂μ : ℝ) : ℂ) := by
  have hFc : ContDiff ℝ Bg.FiniteGap.SmoothOrder (fun q => (F q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hF
  have hGc : ContDiff ℝ Bg.FiniteGap.SmoothOrder (fun q => (G q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hG
  have hp := ((Bg.FieldClass.proof ℂ ι n 0 μ).2.1 _ _ _ _
    (Bg.FiniteGap.funCls_isClass (μ := μ) hFc)
    (Bg.FiniteGap.funCls_isClass (μ := μ) hGc)).2
  simpa [Function.comp_def, funArr, ← Complex.ofReal_mul, integral_complex_ofReal] using hp

/-- The zero-shift form pairing of centred smooth functions is their covariance. -/
theorem centred_pairing {ι : Type} [Fintype ι] {n : ℕ}
    {μ : Measure (Config ι n)} [IsProbabilityMeasure μ]
    {F G : (ι → Amb n) → ℝ} (hF : ContDiff ℝ Bg.FiniteGap.SmoothOrder F)
    (hG : ContDiff ℝ Bg.FiniteGap.SmoothOrder G)
    (hFc : ∫ q, F (ambient q) ∂μ = 0) (hGc : ∫ q, G (ambient q) ∂μ = 0) :
    (massPairing μ 0 (funCls μ (fun q => (G (ambient q) : ℂ)))
      (funCls μ (fun q => (F (ambient q) : ℂ)))).re =
        covariance (F ∘ ambient) (G ∘ ambient) μ := by
  have hfm := (hF.continuous.comp continuous_ambient).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (p := 2) (μ := μ)
  have hgm := (hG.continuous.comp continuous_ambient).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (p := 2) (μ := μ)
  have h1 := scalar_pairing (μ := μ) (F := G) (G := fun _ => 1) hG contDiff_const
  have h2 := scalar_pairing (μ := μ) (F := fun _ => 1) (G := F) contDiff_const hF
  simp only [mul_one, one_mul, hGc, hFc, Complex.ofReal_zero, Complex.ofReal_one] at h1 h2
  rw [massPairing, ite_eq_right (by norm_num), scalar_pairing hG hF, h1, h2,
    mul_zero, sub_zero, Complex.ofReal_re, covariance_eq_sub hfm hgm]
  simp [Function.comp_def, hFc, hGc, mul_comm]

/-- A centred real smooth test has variance equal to its squared complex zero-form norm. -/
theorem centred_variance {ι : Type} [Fintype ι] {n : ℕ}
    {μ : Measure (Config ι n)} [IsProbabilityMeasure μ]
    {F : (ι → Amb n) → ℝ} (hF : ContDiff ℝ Bg.FiniteGap.SmoothOrder F)
    (hFc : ∫ q, F (ambient q) ∂μ = 0) :
    variance (F ∘ ambient) μ = ‖funCls (𝕜 := ℂ) μ (fun q => (F (ambient q) : ℂ))‖ ^ 2 := by
  have hfm := (hF.continuous.comp continuous_ambient).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (p := 2) (μ := μ)
  rw [variance_eq_sub hfm]
  have hp := congrArg (RCLike.re (K := ℂ)) (scalar_pairing (μ := μ) hF hF)
  rw [← norm_sq_eq_re_inner] at hp
  change ‖funCls (𝕜 := ℂ) μ (fun q => (F (ambient q) : ℂ))‖ ^ 2 =
    ∫ q, F (ambient q) * F (ambient q) ∂μ at hp
  simpa only [Pi.pow_apply, Function.comp_apply, hFc, zero_pow (by decide : 2 ≠ 0),
    sub_zero, pow_two] using hp.symm

end SigmaModel.MassPlaneWitness
