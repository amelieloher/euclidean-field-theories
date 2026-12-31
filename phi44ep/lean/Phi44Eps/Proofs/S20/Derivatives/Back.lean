module

public import Phi44Eps.Statements.S20.DerivativeStatements
public import Phi44Eps.Proofs.S20.Chain.Functional
public import Phi44Eps.Proofs.S20.Identity.Tame
public import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S20.Chain.Symbol
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Smoothing
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Measurable

/-!
# Derivatives of a mean given a finer observation

Paper `paper/phi44eps.tex`, lines 8684 and 9255. For `s < t` and `f` in the class `PolyLipschitz` the gradient of `E[f(h_s) | h_t]` at fixed noise is the mean of the gradient of `f`, at every value of `h_t` (`grad_back`): the Gaussian
law of the noise has a density, and `f` is differentiable almost everywhere. The mean is twice continuously differentiable (`contDiff_back`).
-/

public section

open MeasureTheory
open scoped Matrix

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerChainPath LowerIdentity MovingWeights

variable {B : LowerBlock}

theorem exists_polyLip {X : Type} [Fintype X] {f : (X → ℝ) → ℝ} (hf : PolyLipschitz f) : ∃ (C : ℝ) (m : ℕ), PolyLip C m f := by
  obtain ⟨C, m, hC, -, h⟩ := growth_of_polyLipschitz hf
  exact ⟨C, m, hC, h⟩

private theorem window_op (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (t : ℝ) : torusWindowMatrix B.N B.ε (B.len t) ⊤ = op B.N (cutMultiplier B.ε (B.len t)) := by
  ext x y
  rw [op, Matrix.circulant_apply, ← LowerKernel.torusCutKernel_eq hε.le hε1 (B.len_pos hr t)]
  simp [torusWindowMatrix, torusWindowKernel, torusCutKernelTop]

private theorem window_col (t : ℝ) (y : TorusSite B.N) : cutColumn B.N B.ε (B.len t) y = torusWindowMatrix B.N B.ε (B.len t) ⊤ *ᵥ Pi.single y 1 := by
  funext z
  rw [Matrix.mulVec_single_one]
  simp [torusWindowMatrix, torusWindowKernel, torusCutKernelTop, cutColumn]

private theorem window_det (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (t : ℝ) : IsUnit (torusWindowMatrix B.N B.ε (B.len t) ⊤).det := by
  rw [window_op hε hε1 hr]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (posDef_op fun X hX => LowerKernel.cutMultiplier_pos hε.le hε1 (B.len_pos hr t) hX).isUnit

/-- `D_s D_t⁻¹ (D_t δ_y) = D_s δ_y`. -/
theorem backMatrix_col (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (s t : ℝ) (y : TorusSite B.N) :
    backMatrix B s t *ᵥ cutColumn B.N B.ε (B.len t) y = cutColumn B.N B.ε (B.len s) y := by
  rw [window_col t, window_col s, Matrix.mulVec_mulVec, backMatrix, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (window_det hε hε1 hr t), Matrix.mul_one]

/-- The derivative of the mean in any direction. -/
private theorem lineDeriv_back (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) {s t : ℝ} (hst : s < t) {f : B.Fld → ℝ} (hf : PolyLipschitz f) (k e : B.Fld) :
    lineDeriv ℝ (B.back s t f) k e = B.back s t (fun k' => lineDeriv ℝ f k' (backMatrix B s t *ᵥ e)) k := by
  obtain ⟨C, m, h⟩ := exists_polyLip hf
  let L : B.Fld →L[ℝ] B.Fld := (Matrix.mulVecLin (backMatrix B s t)).toContinuousLinearMap
  have hP : IsProbabilityMeasure (backNoise B s t) := isProbabilityMeasure_gaussian _
  have hac : backNoise B s t ≪ volume := by
    rw [backNoise, ObsEnergy.centredGaussian_eq_withDensity (posDef_back hε hε1 hr hst)]
    exact withDensity_absolutelyContinuous _ _
  have hd : ∀ᵐ v ∂backNoise B s t, LineDifferentiableAt ℝ f (L k + v) (L e) := by
    refine hac.ae_le ?_
    have h1 := ae_lineDifferentiableAt (ContinuousLinearMap.id ℝ B.Fld) h (L e) (L k)
    filter_upwards [h1] with v hv
    rw [add_comm]
    exact hv
  exact lineDeriv_mean (ν := backNoise B s t) L h (integrable_norm_pow_gaussian _) e k hd

/-- **The gradient of a mean is the mean of the gradient**, at every point. -/
theorem grad_back (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) {s t : ℝ} (hst : s < t) {f : B.Fld → ℝ} (hf : PolyLipschitz f) (k : B.Fld) (y : TorusSite B.N) :
    B.grad t (B.back s t f) k y = B.back s t (fun k' => B.grad s f k' y) k := by
  rw [LowerBlock.grad, obsGradient, lineDeriv_back hε hε1 hr hst hf, backMatrix_col hε hε1 hr]
  rfl

theorem measurable_grad {f : B.Fld → ℝ} (hf : PolyLipschitz f) (t : ℝ) (y : TorusSite B.N) : Measurable fun k => B.grad t f k y := by
  obtain ⟨_, _, h⟩ := exists_polyLip hf
  exact measurable_lineDeriv h.locallyLipschitz.continuous

theorem grad_growth {f : B.Fld → ℝ} (hf : PolyLipschitz f) (t : ℝ) (y : TorusSite B.N) : ∃ (a : ℝ) (m : ℕ), ∀ k, |B.grad t f k y| ≤ a * (1 + ‖k‖) ^ m := by
  obtain ⟨C, m, h⟩ := exists_polyLip hf
  exact ⟨_, m, fun k => h.abs_lineDeriv_le k _⟩

theorem contDiff_one_of_isTame {X : Type} [Fintype X] {f : (X → ℝ) → ℝ} (h : IsTame f) : ContDiff ℝ 1 f := by
  obtain ⟨C, m, h⟩ := h
  exact contDiff_one_iff_fderiv.2 ⟨h.diff, h.continuous_fderiv⟩

/-- **The mean is twice continuously differentiable.** -/
theorem contDiff_back (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) {s t : ℝ} (hst : s < t) {f : B.Fld → ℝ} (hf : PolyLipschitz f) : ContDiff ℝ 2 (B.back s t f) := by
  obtain ⟨C, m, h⟩ := exists_polyLip hf
  have hc := h.locallyLipschitz.continuous
  have h1 := (isTame_back hε hε1 hr hst hc.measurable h.growth).differentiable
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from (one_add_one_eq_two).symm, contDiff_succ_iff_fderiv_apply]
  refine ⟨h1, fun h => absurd h (by decide), fun e => ?_⟩
  have h2 : (fun k => fderiv ℝ (B.back s t f) k e) = B.back s t fun k' => lineDeriv ℝ f k' (backMatrix B s t *ᵥ e) := by
    funext k
    rw [← (h1 k).lineDeriv_eq_fderiv, lineDeriv_back hε hε1 hr hst hf]
  rw [h2]
  exact contDiff_one_of_isTame (isTame_back hε hε1 hr hst (measurable_lineDeriv hc) fun k => h.abs_lineDeriv_le k _)

/-- The second derivatives of a function in `C²` commute. -/
theorem gradTwo_comm {f : B.Fld → ℝ} (hf : ContDiff ℝ 2 f) (k : B.Fld) (y y' : TorusSite B.N) : B.gradTwo f k y y' = B.gradTwo f k y' y := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have key (y y' : TorusSite B.N) : B.gradTwo f k y y' = fderiv ℝ (fderiv ℝ f) k (cutColumn B.N B.ε (B.len 0) y) (cutColumn B.N B.ε (B.len 0) y') := by
    have e1 : (fun k' => B.grad 0 f k' y') = fun k' => fderiv ℝ f k' (cutColumn B.N B.ε (B.len 0) y') := funext fun k' => grad_eq h1 0 k' y'
    have h3 : HasFDerivAt (fun k' => fderiv ℝ f k' (cutColumn B.N B.ε (B.len 0) y')) ((ContinuousLinearMap.apply ℝ ℝ (cutColumn B.N B.ε (B.len 0) y')).comp (fderiv ℝ (fderiv ℝ f) k)) k :=
      (ContinuousLinearMap.apply ℝ ℝ (cutColumn B.N B.ε (B.len 0) y')).hasFDerivAt.comp k (h2 k).hasFDerivAt
    rw [LowerBlock.gradTwo, e1, LowerBlock.grad, obsGradient, h3.differentiableAt.lineDeriv_eq_fderiv, h3.fderiv]
    rfl
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

end Phi44Eps.Proofs.CoarseDeriv
