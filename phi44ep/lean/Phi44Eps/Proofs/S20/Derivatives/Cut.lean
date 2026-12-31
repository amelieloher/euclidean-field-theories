module

public import Phi44Eps.Statements.S20.DerivativeStatements
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.S20.Derivatives.Amplitude
import Phi44Eps.Proofs.S20.Derivatives.Back
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Smoothing
import Phi44Eps.Proofs.S20.Weights.Covariance

/-!
# The truncated coefficient before the mean

Paper `paper/phi44eps.tex`, line 9257. The function `ϑ(ρ_{-1}(x)/Ξ) w̃(x)` of `h_{-1}` is in the class `PolyLipschitz` (`polyLipschitz_cutTilde`). It vanishes, with its gradient, where `ρ_{-1}(x) ≥ 2Ξ`; elsewhere its gradient is at most
`|∂_y w̃(x)| + C |w̃(x)| |∂_y ρ_{-1}(x)|` (`cutTilde_grad`), almost everywhere.
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerIdentity MovingWeights

variable {B : LowerBlock}

/-- `ϑ(ρ_{-1}(x)/Ξ) w̃(x)` as a function of `h_{-1}`. -/
@[expose] noncomputable def cutTilde (B : LowerBlock) (F : B.Fld → ℝ) (x : TorusSite B.N) (k : B.Fld) : ℝ := bump (B.ρ (-1) k x / B.Ξ) * B.tilde (-1) F k x

private theorem contDiff_bump : ContDiff ℝ 1 bump := (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub contDiff_id)

/-- The derivative of the cutoff function is bounded, and it vanishes on `[2,∞)`. -/
private theorem exists_bump_deriv : ∃ L : ℝ, 0 < L ∧ (∀ s, |deriv bump s| ≤ L) ∧ ∀ s, 2 ≤ s → deriv bump s = 0 := by
  have h1 (s : ℝ) (hs : 2 ≤ s) : deriv bump s = 0 := by
    refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s' => ?_)
    rw [bump_of_two_le hs]
    exact (bump_mem s').1
  have h2 (s : ℝ) (hs : s ≤ 1) : deriv bump s = 0 := by
    refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun s' => ?_)
    have h : bump s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [h]
    exact (bump_mem s').2
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn (contDiff_bump.continuous_deriv le_rfl).continuousOn
  refine ⟨|L| + 1, by positivity, fun s => ?_, h1⟩
  by_cases hs : s ∈ Set.Icc (1 : ℝ) 2
  · exact (hL s hs).trans ((le_abs_self L).trans (by linarith))
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    have h0 : deriv bump s = 0 := hs.elim (fun h => h2 s h.le) fun h => h1 s h.le
    rw [h0, abs_zero]
    positivity

theorem polyLipschitz_tilde {F : B.Fld → ℝ} (hF : IsTrialFunction F) (t : ℝ) (x : TorusSite B.N) : PolyLipschitz fun k => B.tilde t F k x := by
  obtain ⟨C, m, h⟩ := isTame_of_isTrialFunction hF
  refine ⟨C * ‖cutColumn B.N B.ε (B.len t) x‖, m, fun k k' => ?_⟩
  change |zeroWave B.N x + B.grad t F k x - (zeroWave B.N x + B.grad t F k' x)| ≤ _
  rw [add_sub_add_left_eq_sub, grad_eq h.diff, grad_eq h.diff, ← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right (h.deriv_lip k k') (norm_nonneg _)).trans_eq ?_)
  ring

private theorem polyLipschitz_bump (hr : 0 < B.r₀) (x : TorusSite B.N) : PolyLipschitz fun k : B.Fld => bump (B.ρ (-1) k x / B.Ξ) := by
  obtain ⟨L, hL, h1, -⟩ := exists_bump_deriv
  obtain ⟨K, hK, h2⟩ := rho_lipschitz hr (-1) x
  refine ⟨L * (K * |B.Ξ⁻¹|), 0, fun k k' => ?_⟩
  have h3 (a b : ℝ) : |bump a - bump b| ≤ L * |a - b| :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (fun s _ => (contDiff_bump.differentiable one_ne_zero) s) (fun s _ => h1 s) (Set.mem_univ b) (Set.mem_univ a)
  refine (h3 _ _).trans ?_
  rw [pow_zero, mul_one, mul_assoc, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ hL.le
  calc _ ≤ K * ‖k - k'‖ * |B.Ξ⁻¹| := mul_le_mul_of_nonneg_right (h2 k k') (abs_nonneg _)
    _ = _ := by ring

theorem polyLipschitz_cutTilde (hr : 0 < B.r₀) {F : B.Fld → ℝ} (hF : IsTrialFunction F) (x : TorusSite B.N) : PolyLipschitz (cutTilde B F x) :=
  polyLipschitz_mul (polyLipschitz_bump hr x) (polyLipschitz_tilde hF (-1) x)

theorem ae_differentiable {f : B.Fld → ℝ} (hf : PolyLipschitz f) : ∀ᵐ k : B.Fld, DifferentiableAt ℝ f k := by
  obtain ⟨_, _, h⟩ := exists_polyLip hf
  exact FormDomain.ae_differentiableAt_of_locallyLipschitz h.locallyLipschitz

/-- Where the truncation does not vanish the weight is at most `2Ξ`. -/
theorem cutTilde_sq_le (hr : 0 < B.r₀) (hΞ : 2 ≤ B.Ξ) (F : B.Fld → ℝ) (x : TorusSite B.N) (M : ℕ) (k : B.Fld) :
    cutTilde B F x k ^ 2 * (1 + B.ρ (-1) k x) ^ M ≤ (3 * B.Ξ) ^ M * B.tilde (-1) F k x ^ 2 := by
  have hρ := one_le_rho hr (-1) k x
  rcases le_or_gt 2 (B.ρ (-1) k x / B.Ξ) with h | h
  · rw [cutTilde, bump_of_two_le h, zero_mul, zero_pow two_ne_zero, zero_mul]
    positivity
  · rw [div_lt_iff₀ (by linarith)] at h
    have h1 : (1 + B.ρ (-1) k x) ^ M ≤ (3 * B.Ξ) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
    have h2 : cutTilde B F x k ^ 2 ≤ B.tilde (-1) F k x ^ 2 := by
      rw [cutTilde, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (bump_mem _).1 (bump_mem _).2)
    rw [mul_comm]
    exact mul_le_mul h1 h2 (sq_nonneg _) (pow_nonneg (by linarith) M)

/-- **The gradient of the truncated coefficient**, where `w̃(x)` and `ρ_{-1}(x)` are differentiable. -/
theorem cutTilde_grad : ∃ L : ℝ, 0 < L ∧ ∀ B : LowerBlock, 0 < B.r₀ → 2 ≤ B.Ξ → ∀ (F : B.Fld → ℝ) (x : TorusSite B.N) (M : ℕ) (k : B.Fld),
    DifferentiableAt ℝ (fun k => B.tilde (-1) F k x) k → DifferentiableAt ℝ (fun k => B.ρ (-1) k x) k → ∀ y : TorusSite B.N,
      B.grad (-1) (cutTilde B F x) k y ^ 2 * (1 + B.ρ (-1) k x) ^ M ≤
        (3 * B.Ξ) ^ M * (2 * B.grad (-1) (fun k => B.tilde (-1) F k x) k y ^ 2 + L * (B.tilde (-1) F k x ^ 2 * B.grad (-1) (fun k => B.ρ (-1) k x) k y ^ 2)) := by
  obtain ⟨L, hL, h1, h2⟩ := exists_bump_deriv
  refine ⟨2 * L ^ 2, by positivity, fun B hr hΞ F x M k hw hρ y => ?_⟩
  have hρ1 := one_le_rho hr (-1) k x
  have hb : HasFDerivAt (fun k => bump (B.ρ (-1) k x / B.Ξ)) (deriv bump (B.ρ (-1) k x / B.Ξ) • (B.Ξ⁻¹ • fderiv ℝ (fun k => B.ρ (-1) k x) k)) k := by
    have h3 : HasFDerivAt (fun k => B.ρ (-1) k x / B.Ξ) (B.Ξ⁻¹ • fderiv ℝ (fun k => B.ρ (-1) k x) k) k := by
      simpa only [div_eq_inv_mul, smul_eq_mul] using hρ.hasFDerivAt.const_mul B.Ξ⁻¹
    exact ((contDiff_bump.differentiable one_ne_zero) _).hasDerivAt.comp_hasFDerivAt k h3
  have hd := hb.mul hw.hasFDerivAt
  have e1 : B.grad (-1) (cutTilde B F x) k y = bump (B.ρ (-1) k x / B.Ξ) * B.grad (-1) (fun k => B.tilde (-1) F k x) k y +
      B.tilde (-1) F k x * (deriv bump (B.ρ (-1) k x / B.Ξ) * (B.Ξ⁻¹ * B.grad (-1) (fun k => B.ρ (-1) k x) k y)) := by
    have h3 : DifferentiableAt ℝ (cutTilde B F x) k := hd.differentiableAt
    simp only [LowerBlock.grad, obsGradient]
    rw [h3.lineDeriv_eq_fderiv, hw.lineDeriv_eq_fderiv, hρ.lineDeriv_eq_fderiv]
    exact congrArg (fun T : B.Fld →L[ℝ] ℝ => T (cutColumn B.N B.ε (B.len (-1)) y)) hd.fderiv
  set a := B.grad (-1) (fun k => B.tilde (-1) F k x) k y
  set b := B.grad (-1) (fun k => B.ρ (-1) k x) k y
  set v := B.tilde (-1) F k x
  rw [e1]
  rcases le_or_gt 2 (B.ρ (-1) k x / B.Ξ) with h | h
  · rw [bump_of_two_le h, h2 _ h]
    simp only [zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · have h3 := bump_mem (B.ρ (-1) k x / B.Ξ)
    have h4 := h1 (B.ρ (-1) k x / B.Ξ)
    set p := bump (B.ρ (-1) k x / B.Ξ)
    set q := deriv bump (B.ρ (-1) k x / B.Ξ)
    rw [div_lt_iff₀ (by linarith)] at h
    have h5 : (1 + B.ρ (-1) k x) ^ M ≤ (3 * B.Ξ) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
    have h6 : (p * a + v * (q * (B.Ξ⁻¹ * b))) ^ 2 ≤ 2 * a ^ 2 + 2 * L ^ 2 * (v ^ 2 * b ^ 2) := by
      have h7 : p ^ 2 ≤ 1 := pow_le_one₀ h3.1 h3.2
      have h8 : q ^ 2 ≤ L ^ 2 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
      have h9 : (B.Ξ⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ (by linarith))
      calc _ ≤ 2 * (p * a) ^ 2 + 2 * (v * (q * (B.Ξ⁻¹ * b))) ^ 2 := by linarith [add_sq_le (a := p * a) (b := v * (q * (B.Ξ⁻¹ * b)))]
        _ = 2 * (p ^ 2 * a ^ 2) + 2 * (q ^ 2 * (B.Ξ⁻¹) ^ 2 * (v ^ 2 * b ^ 2)) := by ring
        _ ≤ 2 * (1 * a ^ 2) + 2 * (L ^ 2 * 1 * (v ^ 2 * b ^ 2)) := by gcongr
        _ = _ := by ring
    rw [mul_comm]
    exact mul_le_mul h5 h6 (sq_nonneg _) (pow_nonneg (by linarith) M)

end Phi44Eps.Proofs.CoarseDeriv
