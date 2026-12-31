module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S8b.Flow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Phi44.Proofs.S1314.TwoGrad.ClippedTest
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S12.OneForm.Smooth

/-!
# Real smooth approximation of the test

Projecting a smooth approximant onto the real axis cannot
increase its distance to an almost-everywhere real function
or an almost-everywhere real partial derivative.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs.TwoGrad

private noncomputable def realProjection : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.reCLM

private theorem realProjection_apply (z : ℂ) : realProjection z = (z.re : ℂ) := rfl

private theorem projection_fixed {z : ℂ} (h : z.im = 0) : realProjection z = z := by
  rw [realProjection_apply]
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im, h]

private theorem projection_contraction (z : ℂ) : ‖realProjection z‖ ≤ ‖z‖ := by
  rw [realProjection_apply, Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm z

private theorem projection_error_le {X : Type*} {μ : Measure (X → ℝ)}
    {f v : (X → ℝ) → ℂ} (hv : ∀ᵐ φ ∂μ, (v φ).im = 0) :
    sqNorm μ (fun φ => realProjection (f φ) - v φ) ≤ sqNorm μ (f - v) := by
  apply lintegral_mono_ae
  filter_upwards [hv] with φ hφ
  have hh : ‖realProjection (f φ) - v φ‖ ≤ ‖f φ - v φ‖ := by
    conv_lhs => rw [← projection_fixed hφ, ← map_sub]
    exact projection_contraction _
  have he : ‖realProjection (f φ) - v φ‖ₑ ≤ ‖f φ - v φ‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hh
  exact pow_le_pow_left' he _

/-- Smooth form-norm approximation for a real test, with a
pointwise real approximant and a.e. bounds on the input. -/
public theorem approx_smooth_real_test {X : Type*} [Fintype X] [DecidableEq X]
    {H : (X → ℝ) → ℝ} (hH : Continuous H) (hD : HasGibbsDensity H)
    {w : (X → ℝ) → ℂ} {W : (X → ℝ) → X → ℂ} (hw : IsWeakGrad (gibbsLaw H) w W)
    (hr : ∀ᵐ φ ∂gibbsLaw H, (w φ).im = 0)
    (hR : ∀ i, ∀ᵐ φ ∂gibbsLaw H, (W φ i).im = 0)
    {ε : ℝ} (hε : 0 < ε) :
    let μ := gibbsLaw H
    ∃ (q : (X → ℝ) → ℂ), ContDiff ℝ ∞ q ∧ (∀ φ, (q φ).im = 0) ∧
      MemLp q 2 μ ∧ (∀ x, MemLp (fun φ => partialAt q x φ) 2 μ) ∧
      Real.sqrt (sqNorm μ (q - w)).toReal < ε ∧
        ∀ x, Real.sqrt (sqNorm μ (fun φ => partialAt q x φ - W φ x)).toReal < ε := by
  intro μ
  obtain ⟨q, hqD, hq, hQ, hqw, hQW⟩ := approx_smooth_clipped_test hH hD hw hε
  let f := realProjection ∘ q
  have hf : ContDiff ℝ ∞ f := realProjection.contDiff.comp hqD
  have he (i : X) (φ : X → ℝ) :
      partialAt f i φ = realProjection (partialAt q i φ) := by
    have hh := realProjection.hasFDerivAt.comp φ (hqD.differentiable (by simp) φ).hasFDerivAt
    change HasFDerivAt f _ φ at hh
    rw [partialAt, hh.fderiv, ContinuousLinearMap.comp_apply, ← partialAt]
  have hNorm {u : (X → ℝ) → ℂ} (hu : MemLp u 2 μ) : MemLp (realProjection ∘ u) 2 μ :=
    hu.mono (realProjection.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (ae_of_all _ fun φ => projection_contraction (u φ))
  refine ⟨f, hf, fun φ => Complex.ofReal_im _, hNorm hq, fun i => ?_, ?_, ?_⟩
  · have H := hNorm (hQ i)
    exact H.ae_eq (ae_of_all _ fun φ => (he i φ).symm)
  · exact (Real.sqrt_le_sqrt (ENNReal.toReal_mono (scalar_sqNorm_ne_top (hq.sub hw.1))
      (projection_error_le (f := q) hr))).trans_lt hqw
  · intro x
    simp_rw [he]
    exact (Real.sqrt_le_sqrt (ENNReal.toReal_mono (scalar_sqNorm_ne_top ((hQ x).sub (hw.2.1 x)))
      (projection_error_le (f := fun φ => partialAt q x φ) (hR x)))).trans_lt (hQW x)

end Phi44.Proofs.TwoGrad
