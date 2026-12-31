module

public import Phi44Eps.Defs.S20.Trial
public import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.S20.Chain.Symbol
import Phi44Eps.Proofs.S20.Identity.Smoothing
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Weights.Size

/-!
# The means given a finer observation are smooth

Paper `paper/phi44eps.tex`, lines 8660, 8681 and 8716. For `s < t` the noise of `h_s = D_s D_t⁻¹ h_t + ζ'_s` has a positive definite covariance, because its symbol is `D_s (D_t - D_s) / D_t`. So `back s t f` is in the class of functions that are
differentiated twice for every measurable `f` of polynomial growth (`isTame_back`). This holds for `w` and `w̄` (`isTame_w`, `isTame_wbar`). The last theorem is e.lower.k, `∂_y u_t(x) = k_t(x-y)`.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Phi44Eps.Proofs.LowerIdentity

variable {B : LowerBlock} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀)
include hε hε1 hr

private theorem window_eq (t : ℝ) : torusWindowMatrix B.N B.ε (B.len t) ⊤ = LowerChainPath.op B.N (B.symD t) := by
  ext x y
  rw [LowerChainPath.op, Matrix.circulant_apply]
  refine Eq.trans ?_ (LowerKernel.torusCutKernel_eq hε.le hε1 (B.len_pos hr t) (x - y))
  simp [torusWindowMatrix, torusWindowKernel, torusCutKernelTop]

private theorem symD_lt {s t : ℝ} (hst : s < t) {X : ℝ} (hX : 0 ≤ X) : B.symD s X < B.symD t X := by
  refine strictMono_of_deriv_pos (f := fun t => B.symD t X) (fun t => ?_) hst
  rw [(LowerKernel.hasDerivAt_symD hε hε1 hr t hX).deriv]
  have h1 := LowerKernel.d_pos hε hε1 hr t
  have h2 := (LowerKernel.alpha_bounds hε hε1).1
  exact mul_pos (mul_pos (by linarith) h1) (Real.exp_pos _)

/-- The covariance `D_s - D_s D_t⁻¹ D_s` is positive definite for `s < t`. -/
theorem posDef_back {s t : ℝ} (hst : s < t) :
    (torusWindowMatrix B.N B.ε (B.len s) ⊤ - torusWindowMatrix B.N B.ε (B.len s) ⊤ * (torusWindowMatrix B.N B.ε (B.len t) ⊤)⁻¹ * torusWindowMatrix B.N B.ε (B.len s) ⊤).PosDef := by
  have hp (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : 0 < B.symD t X := LowerKernel.cutMultiplier_pos hε.le hε1 (B.len_pos hr t) hX
  rw [window_eq hε hε1 hr, window_eq hε hε1 hr, LowerChainPath.op_inv fun X hX => (hp t hX).ne', LowerChainPath.op_mul, LowerChainPath.op_mul, LowerChainPath.op_sub]
  refine LowerChainPath.posDef_op fun X hX => ?_
  have h1 := hp s hX
  have h2 := hp t hX
  have h3 := symD_lt hε hε1 hr hst hX
  have e : B.symD s X - B.symD s X * (B.symD t X)⁻¹ * B.symD s X = B.symD s X * (B.symD t X - B.symD s X) * (B.symD t X)⁻¹ := by
    field_simp
  rw [e]
  exact mul_pos (mul_pos h1 (sub_pos.2 h3)) (inv_pos.2 h2)

/-- The mean of a measurable function of polynomial growth given a strictly finer observation is smooth. -/
theorem isTame_back {s t : ℝ} (hst : s < t) {f : B.Fld → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ} (hb : ∀ k, |f k| ≤ C * (1 + ‖k‖) ^ m) : IsTame (B.back s t f) :=
  (isTame_shift (posDef_back hε hε1 hr hst) hf hb).comp_clm (Matrix.mulVecLin (MovingWeights.backMatrix B s t)).toContinuousLinearMap

omit hε hε1 hr in
/-- The mean of a smooth function given a finer observation is smooth. -/
theorem IsTame.back {f : B.Fld → ℝ} (hf : IsTame f) (s t : ℝ) : IsTame (B.back s t f) :=
  have _hP := isProbabilityMeasure_gaussian (torusWindowMatrix B.N B.ε (B.len s) ⊤ -
    torusWindowMatrix B.N B.ε (B.len s) ⊤ * (torusWindowMatrix B.N B.ε (B.len t) ⊤)⁻¹ * torusWindowMatrix B.N B.ε (B.len s) ⊤)
  hf.mean (integrable_norm_pow_gaussian _) (Matrix.mulVecLin (MovingWeights.backMatrix B s t)).toContinuousLinearMap

/-! ### The functions `w` and `w̄` -/

omit hε hε1 hr in
theorem grad_eq {F : B.Fld → ℝ} (hF : Differentiable ℝ F) (t : ℝ) (k : B.Fld) (y : TorusSite B.N) : B.grad t F k y = fderiv ℝ F k (cutColumn B.N B.ε (B.len t) y) :=
  (hF k).lineDeriv_eq_fderiv

omit hε hε1 hr in
theorem tilde_growth {F : B.Fld → ℝ} (hF : IsTame F) (t : ℝ) (x : TorusSite B.N) : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ k, |B.tilde t F k x| ≤ C * (1 + ‖k‖) ^ m := by
  obtain ⟨C, m, h⟩ := hF
  have hC := h.nonneg
  refine ⟨|zeroWave B.N x| + C * ‖cutColumn B.N B.ε (B.len t) x‖, m, by positivity, fun k => ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + ‖k‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg k])
  rw [LowerBlock.tilde, grad_eq h.diff]
  refine (abs_add_le _ _).trans ?_
  have h2 : |fderiv ℝ F k (cutColumn B.N B.ε (B.len t) x)| ≤ C * (1 + ‖k‖) ^ m * ‖cutColumn B.N B.ε (B.len t) x‖ :=
    ((fderiv ℝ F k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h.deriv_growth k) (norm_nonneg _))
  nlinarith [abs_nonneg (zeroWave B.N x)]

omit hε hε1 hr in
theorem bump_mem (x : ℝ) : 0 ≤ bump x ∧ bump x ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

omit hε hε1 hr in
theorem continuous_bump : Continuous bump := Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)

omit hε hε1 hr in
theorem measurable_cut {F : B.Fld → ℝ} (hF : IsTrialFunction F) (x : TorusSite B.N) : Measurable fun k => bump (B.ρ (-1) k x / B.Ξ) * B.tilde (-1) F k x :=
  (continuous_bump.measurable.comp ((MovingWeights.measurable_rho B (-1) x).div_const _)).mul (MovingWeights.measurable_tilde hF (-1) x)

omit hε hε1 hr in
theorem abs_cut_le (F : B.Fld → ℝ) (x : TorusSite B.N) (k : B.Fld) : |bump (B.ρ (-1) k x / B.Ξ) * B.tilde (-1) F k x| ≤ |B.tilde (-1) F k x| := by
  rw [abs_mul, abs_of_nonneg (bump_mem _).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (bump_mem _).2

theorem isTame_w {F : B.Fld → ℝ} (hF : IsTrialFunction F) (x : TorusSite B.N) : IsTame fun k => B.w F k x := by
  obtain ⟨C, m, -, h⟩ := tilde_growth (isTame_of_isTrialFunction hF) (-1) x
  exact isTame_back hε hε1 hr (by norm_num) (MovingWeights.measurable_tilde hF (-1) x) h

theorem isTame_wbar {F : B.Fld → ℝ} (hF : IsTrialFunction F) (x : TorusSite B.N) : IsTame fun k => B.wbar F k x := by
  obtain ⟨C, m, -, h⟩ := tilde_growth (isTame_of_isTrialFunction hF) (-1) x
  exact isTame_back hε hε1 hr (by norm_num) (measurable_cut hF x) fun k => (abs_cut_le F x k).trans (h k)

/-! ### The gradient of `u_t` -/

/-- `∂_y u_t(x) = k_t(x-y)` (e.lower.k, line 8704). -/
theorem u_cutColumn (t : ℝ) (x y : TorusSite B.N) : B.u t (cutColumn B.N B.ε (B.len t) y) x = B.kKer t (x - y) := by
  have e : B.symk t = fun X => (B.d t)⁻¹ * (B.symF t X * B.symD t X) := by
    funext X
    rw [LowerBlock.symk]
    ring
  rw [LowerBlock.kKer, e, LowerKernel.op_const_mul]
  change (B.d t)⁻¹ * ∑ z, B.op (B.symF t) (x - z) * torusCutKernel B.N B.ε (B.len t) (z - y) = (B.d t)⁻¹ * torusLaplaceKernel B.N (fun X => B.symF t X * B.symD t X) (x - y)
  rw [LowerKernel.torusLaplaceKernel_mul, ← Equiv.sum_comp (Equiv.subRight y) fun z => torusLaplaceKernel B.N (B.symF t) (x - y - z) * torusLaplaceKernel B.N (B.symD t) z]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [LowerKernel.torusCutKernel_eq hε.le hε1 (B.len_pos hr t), Equiv.subRight_apply, sub_sub_sub_cancel_right]
  rfl

end Phi44Eps.Proofs.LowerIdentity
