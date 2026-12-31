module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S8b.Flow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Phi44.Proofs.S1314.TwoGrad.SmoothTest
import Phi44.Proofs.S1314.TwoGrad.WeakDomain
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.BochnerBound
import Phi44.Proofs.S12.OneForm.Smooth
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Smooth bounded tests at the testing level

A component of the weak test is first approximated in the
form norm. A smooth scalar clipping supplies the bounded
input of the noise score in Step 3 while preserving the
energy bounds used in Step 6.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs.TwoGrad

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Clipping a smooth test incurs no extra weak domain conditions.
Both the value and the derivative obey pointwise norm bounds. -/
public theorem clip_smooth_test {μ : Measure (X → ℝ)}
    {C a : ℝ} (hC : 0 ≤ C) (_ha : 0 < a) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ z, ‖z‖ ≤ a → f z = z)
    (hf₁ : ∀ z, ‖f z‖ ≤ ‖z‖) (hf₂ : ∀ z, ‖z - f z‖ ≤ ‖z‖)
    (hf₃ : ∀ z, ‖f z‖ ≤ 2 * a) (hfD : ∀ z, ‖fderiv ℝ f z‖ ≤ C)
    (q : (X → ℝ) → ℂ) (hq : ContDiff ℝ ∞ q) (hqL : MemLp q 2 μ)
    (hQ : ∀ x, MemLp (fun φ => partialAt q x φ) 2 μ) :
    let E := {φ | a < ‖q φ‖}
    let v := f ∘ q
    MeasurableSet E ∧
    IsWeakGrad μ v (classicalGrad v) ∧ (∀ φ, ‖v φ‖ ≤ 2 * a) ∧
    (∀ φ, φ ∉ E → q φ = v φ) ∧ (∀ φ, ‖q φ - v φ‖ ≤ ‖q φ‖) ∧
    (sqNorm μ v).toReal ≤ (sqNorm μ q).toReal ∧
    (sqNormField μ (classicalGrad v)).toReal ≤ C ^ 2 * (sqNormField μ (classicalGrad q)).toReal := by
  intro E v
  have hv : ContDiff ℝ ∞ v := hf.comp hq
  have hvL : MemLp v 2 μ :=
    hqL.mono hv.continuous.aestronglyMeasurable (ae_of_all _ fun φ => hf₁ (q φ))
  have hDeriv (i : X) (φ : X → ℝ) : ‖partialAt v i φ‖ ≤ C * ‖partialAt q i φ‖ := by
    have hF := (hf.differentiable (by simp) (q φ)).hasFDerivAt.comp φ
      (hq.differentiable (by simp) φ).hasFDerivAt
    change HasFDerivAt v _ φ at hF
    rw [partialAt, hF.fderiv, ContinuousLinearMap.comp_apply, ← partialAt]
    exact ((fderiv ℝ f (q φ)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hfD _) (norm_nonneg _))
  have hVL (i) : MemLp (fun φ => partialAt v i φ) 2 μ := by
    refine ((hQ i).const_mul ((C : ℝ) : ℂ)).mono
      (OneForm.smoothPartial hv i).continuous.aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact hDeriv i φ
  have hE : MeasurableSet E := measurableSet_lt measurable_const hq.continuous.norm.measurable
  refine ⟨hE, weakGrad_of_smooth hv hvL hVL, fun φ => hf₃ _,
    fun φ hφ => (hf₀ (q φ) (le_of_not_gt hφ)).symm, fun φ => hf₂ _, ?_, ?_⟩
  · have h' : sqNorm μ v ≤ sqNorm μ q := lintegral_mono fun φ =>
      pow_le_pow_left' (show ‖v φ‖ₑ ≤ ‖q φ‖ₑ from by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hf₁ _)) _
    exact ENNReal.toReal_mono (scalar_sqNorm_ne_top hqL) h'
  · change (sqNormField μ (fun φ i => partialAt v i φ)).toReal ≤
      C ^ 2 * (sqNormField μ (fun φ i => partialAt q i φ)).toReal
    rw [← integral_normsq_field hVL, ← integral_normsq_field hQ, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun i _ => OneForm.integrableNormSq (hVL i))
      ((integrable_finsetSum _ fun i _ => OneForm.integrableNormSq (hQ i)).const_mul _) fun φ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (hDeriv i φ) 2).trans_eq (mul_pow _ _ _)

/-- The clipped test component can be prepared from a weak
gradient by a smooth form-norm approximation. -/
public theorem approx_smooth_clipped_test {H : (X → ℝ) → ℝ} (hH : Continuous H) (hD : HasGibbsDensity H)
    {w : (X → ℝ) → ℂ} {W : (X → ℝ) → X → ℂ} (hw : IsWeakGrad (gibbsLaw H) w W)
    {ε : ℝ} (hε : 0 < ε) :
    let μ := gibbsLaw H
    ∃ (q : (X → ℝ) → ℂ), ContDiff ℝ ∞ q ∧
      ∃ (_hq : MemLp q 2 μ) (_hQ : ∀ x, MemLp (fun φ => partialAt q x φ) 2 μ),
        Real.sqrt (sqNorm μ (q - w)).toReal < ε ∧
        ∀ x, Real.sqrt (sqNorm μ (fun φ => partialAt q x φ - W φ x)).toReal < ε := by
  intro μ
  obtain ⟨q, hqs, _, hq, hQ, hqw, hQW⟩ := weakGrad_smooth_test hH hD hw hε
  refine ⟨q, hqs, hq, hQ, ?_, ?_⟩
  · rw [scalar_norm_eq (hq.sub hw.1), MemLp.toLp_sub hq hw.1, ← dist_eq_norm]
    exact hqw
  · intro x
    change Real.sqrt (sqNorm (gibbsLaw H) ((fun φ => partialAt q x φ) - (fun φ => W φ x))).toReal < ε
    rw [scalar_norm_eq ((hQ x).sub (hw.2.1 x)), MemLp.toLp_sub, ← dist_eq_norm]
    exact hQW x

end Phi44.Proofs.TwoGrad
