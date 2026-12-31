module

public import Phi44Eps.Proofs.S20.Chain.Functional
public import Phi44Eps.Proofs.S20.Identity.Tame
public import Phi44Eps.Proofs.S20.Step.Data
import Phi44Eps.Proofs.S20.Chain.Symbol
import Phi44Eps.Proofs.S20.Derivatives.Amplitude
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.PsiBar
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Covariance

/-!
# Differentiable functions in the class of line 8660

`Reg f`: the function `f` is differentiable and locally Lipschitz with polynomial constants. The class is closed under sums, products and linear maps. The gradient of `ψ̄` is in this class (`reg_gradPsiBar`): the second derivatives in the
directions `D_0 δ_y` are bounded by (e.lower.ddpsi), and these directions span the space of the fields.
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerStep

open LowerChainPath LowerIdentity LowerKernel MovingWeights

section General

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f g : E → ℝ}

/-- Differentiable, and locally Lipschitz with polynomial constants. -/
@[expose] def Reg (f : E → ℝ) : Prop := Differentiable ℝ f ∧ ∃ (C : ℝ) (m : ℕ), PolyLip C m f

theorem reg_of_isTame (h : IsTame f) : Reg f := ⟨h.differentiable, h.polyLip⟩

theorem Reg.add (hf : Reg f) (hg : Reg g) : Reg fun x => f x + g x := by
  obtain ⟨hf, C, m, hC, h⟩ := hf
  obtain ⟨hg, D, n, hD, h'⟩ := hg
  refine ⟨hf.add hg, C + D, m + n, add_nonneg hC hD, fun x y => ?_⟩
  have h1 : 1 ≤ 1 + ‖x‖ + ‖y‖ := by linarith [norm_nonneg x, norm_nonneg y]
  calc _ ≤ |f x - f y| + |g x - g y| := by rw [add_sub_add_comm]; exact abs_add_le _ _
    _ ≤ C * (1 + ‖x‖ + ‖y‖) ^ (m + n) * ‖x - y‖ + D * (1 + ‖x‖ + ‖y‖) ^ (m + n) * ‖x - y‖ := by
        refine add_le_add ((h x y).trans ?_) ((h' x y).trans ?_)
        · have := pow_le_pow_right₀ h1 (show m ≤ m + n by omega)
          gcongr
        · have := pow_le_pow_right₀ h1 (show n ≤ m + n by omega)
          gcongr
    _ = _ := by ring

theorem reg_const (c : ℝ) : Reg fun _ : E => c := ⟨differentiable_const _, 0, 0, le_rfl, fun x y => by simp⟩

theorem Reg.mul (hf : Reg f) (hg : Reg g) : Reg fun x => f x * g x := by
  obtain ⟨hf, C, m, h⟩ := hf
  obtain ⟨hg, D, n, h'⟩ := hg
  have hC := h.1
  have hD := h'.1
  set A := |f 0| + C
  set A' := |g 0| + D
  have hA : 0 ≤ A := by positivity
  have hA' : 0 ≤ A' := by positivity
  refine ⟨hf.mul hg, A * D + A' * C, m + n + 1, by positivity, fun x y => ?_⟩
  have h0 := norm_nonneg x
  have h0' := norm_nonneg y
  have g1 : |f x| ≤ A * (1 + ‖x‖ + ‖y‖) ^ (m + 1) := (h.growth x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hA)
  have g2 : |g y| ≤ A' * (1 + ‖x‖ + ‖y‖) ^ (n + 1) := (h'.growth y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hA')
  calc _ = |f x * (g x - g y) + g y * (f x - f y)| := by congr 1; ring
    _ ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ A * (1 + ‖x‖ + ‖y‖) ^ (m + 1) * (D * (1 + ‖x‖ + ‖y‖) ^ n * ‖x - y‖) + A' * (1 + ‖x‖ + ‖y‖) ^ (n + 1) * (C * (1 + ‖x‖ + ‖y‖) ^ m * ‖x - y‖) :=
        add_le_add (mul_le_mul g1 (h'.2 x y) (abs_nonneg _) (by positivity)) (mul_le_mul g2 (h.2 x y) (abs_nonneg _) (by positivity))
    _ = _ := by ring

theorem Reg.sub (hf : Reg f) (hg : Reg g) : Reg fun x => f x - g x := by
  have h := hf.add ((reg_const (-1)).mul hg)
  simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using h

theorem reg_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (h : ∀ i, Reg (f i)) : Reg fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using reg_const (E := E) 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

theorem Reg.comp_clm (hf : Reg f) (L : E' →L[ℝ] E) : Reg fun x => f (L x) := by
  obtain ⟨hf, C, m, hC, h⟩ := hf
  refine ⟨hf.comp L.differentiable, C * (1 + ‖L‖) ^ m * ‖L‖, m, by positivity, fun x y => (h _ _).trans ?_⟩
  have h1 : 1 + ‖L x‖ + ‖L y‖ ≤ (1 + ‖L‖) * (1 + ‖x‖ + ‖y‖) := by
    have := L.le_opNorm x
    have := L.le_opNorm y
    nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg L]
  have h2 : ‖L x - L y‖ ≤ ‖L‖ * ‖x - y‖ := by rw [← map_sub]; exact L.le_opNorm _
  calc _ ≤ C * ((1 + ‖L‖) * (1 + ‖x‖ + ‖y‖)) ^ m * (‖L‖ * ‖x - y‖) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- A function whose derivative has polynomial growth. -/
theorem reg_of_fderiv (hf : Differentiable ℝ f) {C : ℝ} {m : ℕ} (hC : 0 ≤ C) (h : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) : Reg f := by
  refine ⟨hf, C, m, hC, fun x y => ?_⟩
  refine (convex_closedBall (0 : E) (‖x‖ + ‖y‖)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hf z) (fun z hz => (h z).trans ?_) ?_ ?_
  · rw [mem_closedBall_zero_iff] at hz
    rw [add_assoc]
    gcongr
  · rw [mem_closedBall_zero_iff]
    linarith [norm_nonneg x]
  · rw [mem_closedBall_zero_iff]
    linarith [norm_nonneg y]

theorem fd_add (hf : Reg f) (hg : Reg g) (q b : E) : fderiv ℝ (fun x => f x + g x) q b = fderiv ℝ f q b + fderiv ℝ g q b := by
  rw [fderiv_fun_add (hf.1 q) (hg.1 q)]
  rfl

theorem fd_sub (hf : Reg f) (hg : Reg g) (q b : E) : fderiv ℝ (fun x => f x - g x) q b = fderiv ℝ f q b - fderiv ℝ g q b := by
  rw [fderiv_fun_sub (hf.1 q) (hg.1 q)]
  rfl

theorem fd_mul (hf : Reg f) (hg : Reg g) (q b : E) : fderiv ℝ (fun x => f x * g x) q b = fderiv ℝ f q b * g q + f q * fderiv ℝ g q b := by
  rw [fderiv_fun_mul (hf.1 q) (hg.1 q)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem fd_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (h : ∀ i, Reg (f i)) (q b : E) : fderiv ℝ (fun x => ∑ i ∈ s, f i x) q b = ∑ i ∈ s, fderiv ℝ (f i) q b := by
  rw [fderiv_fun_sum fun i _ => (h i).1 q, _root_.sum_apply]

theorem fd_comp (hf : Reg f) (L : E' →L[ℝ] E) (q b : E') : fderiv ℝ (fun x => f (L x)) q b = fderiv ℝ f (L q) (L b) := by
  have h : HasFDerivAt (fun x => f (L x)) ((fderiv ℝ f (L q)).comp L) q := (hf.1 (L q)).hasFDerivAt.comp q L.hasFDerivAt
  rw [h.fderiv]
  rfl

end General

/-! ### The gradient of `ψ̄` -/

variable {B : LowerBlock} {S : StaticConstants} {G : GoodTorusConstants} {c C R E : ℝ}

/-- The columns of `D_0` span the space of the fields. -/
private theorem exists_span (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) : ∃ T : B.Fld →L[ℝ] B.Fld, ∀ e, e = ∑ z, T e z • cutColumn B.N B.ε (B.len 0) z := by
  set D := torusWindowMatrix B.N B.ε (B.len 0) ⊤ with hD
  have h1 : D = LowerChainPath.op B.N (cutMultiplier B.ε (B.len 0)) := by
    ext x y
    rw [LowerChainPath.op, Matrix.circulant_apply, ← LowerKernel.torusCutKernel_eq hε.le hε1 (B.len_pos hr 0)]
    simp [hD, torusWindowMatrix, torusWindowKernel, torusCutKernelTop]
  have h2 : IsUnit D.det := by
    rw [h1]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (posDef_op fun X hX => LowerKernel.cutMultiplier_pos hε.le hε1 (B.len_pos hr 0) hX).isUnit
  refine ⟨(Matrix.mulVecLin D⁻¹).toContinuousLinearMap, fun e => ?_⟩
  have h3 : D *ᵥ (D⁻¹ *ᵥ e) = e := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h2, Matrix.one_mulVec]
  funext x
  conv_lhs => rw [← h3]
  rw [Finset.sum_apply]
  refine sum_congr rfl fun z _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  simp [hD, torusWindowMatrix, torusWindowKernel, torusCutKernelTop, cutColumn]

theorem reg_psiBar (hF : Facts S G c C B R) (hD : Data B E) (x : TorusSite B.N) : Reg fun k => B.psiBar k x := by
  refine ⟨(hD.smooth_psi x).differentiable (by norm_num), ?_⟩
  obtain ⟨C, m, hC, -, h⟩ := growth_of_polyLipschitz (polyLipschitz_psiBar hF.ε_pos hF.ε_le hF.param hF.r_pos x)
  exact ⟨C, m, hC, h⟩

/-- The gradient of a function in `C²` is differentiable. -/
theorem differentiable_grad {f : B.Fld → ℝ} (hf : ContDiff ℝ 2 f) (y : TorusSite B.N) : Differentiable ℝ fun k => B.grad 0 f k y := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e1 : (fun k => B.grad 0 f k y) = fun k => fderiv ℝ f k (cutColumn B.N B.ε (B.len 0) y) := funext fun k => grad_eq h1 0 k y
  rw [e1]
  exact h2.clm_apply (differentiable_const _)

theorem reg_gradPsiBar (hF : Facts S G c C B R) (hD : Data B E) (x y : TorusSite B.N) : Reg fun k => B.grad 0 (fun k' => B.psiBar k' x) k y := by
  have hr := hF.r_pos
  have hE := hD.one_le
  have hε := hF.ε_pos
  have hd := differentiable_grad (hD.smooth_psi x) y
  obtain ⟨T, hT⟩ := exists_span hε hF.ε_le hr
  obtain ⟨K, hK, hρ⟩ := CoarseDeriv.rho_lipschitz (B := B) hr 0 x
  set A := ∑ z, E * B.ε * B.K * B.r₀ ^ ((3 - B.α) / 2) * B.lZero (x - z) * B.lZero (x - y) with hA
  have hl (z : TorusSite B.N) : 0 ≤ B.lZero z := mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (wt_pos hr z).le _)
  have hra := Real.rpow_nonneg hr.le ((3 - B.α) / 2)
  have hA0 : 0 ≤ A := sum_nonneg fun z _ => by have := hl (x - z); have := hl (x - y); positivity
  have hρ0 : 0 ≤ B.ρ 0 (0 : B.Fld) x := zero_le_one.trans (one_le_rho hr 0 _ x)
  refine reg_of_fderiv hd (C := ‖T‖ * A * (B.ρ 0 (0 : B.Fld) x + |K|) ^ 2) (m := 2) (by positivity) fun k => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  have h1 : B.ρ 0 k x ≤ (B.ρ 0 (0 : B.Fld) x + |K|) * (1 + ‖k‖) := by
    have h2 := (le_abs_self _).trans (hρ k 0)
    rw [sub_zero] at h2
    nlinarith [norm_nonneg k, le_abs_self K, abs_nonneg K]
  have h3 : B.ρ 0 k x ^ 2 ≤ (B.ρ 0 (0 : B.Fld) x + |K|) ^ 2 * (1 + ‖k‖) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (zero_le_one.trans (one_le_rho hr 0 k x)) h1 2
  have h4 : fderiv ℝ (fun k => B.grad 0 (fun k' => B.psiBar k' x) k y) k e = ∑ z, T e z * B.gradTwo (fun k' => B.psiBar k' x) k z y := by
    conv_lhs => rw [hT e]
    rw [map_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [map_smul, smul_eq_mul, LowerBlock.gradTwo, grad_eq hd]
  rw [h4]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ z, ‖T‖ * ‖e‖ * (E * B.ε * B.K * B.r₀ ^ ((3 - B.α) / 2) * B.lZero (x - z) * B.lZero (x - y) * B.ρ 0 k x ^ 2) := by
        refine sum_le_sum fun z _ => ?_
        rw [abs_mul]
        refine mul_le_mul ((norm_le_pi_norm (T e) z).trans (T.le_opNorm e)) ((hD.ddpsi x k z y).trans_eq (by ring)) (abs_nonneg _) (by positivity)
    _ = ‖T‖ * ‖e‖ * A * B.ρ 0 k x ^ 2 := by
        rw [← mul_sum, ← sum_mul, hA]
        ring
    _ ≤ ‖T‖ * ‖e‖ * A * ((B.ρ 0 (0 : B.Fld) x + |K|) ^ 2 * (1 + ‖k‖) ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- The gradient of a function that is differentiated twice and lies in the class of line 8660. -/
theorem reg_grad {f : B.Fld → ℝ} (hf : ContDiff ℝ 2 f) (h : IsTame f) (y : TorusSite B.N) : Reg fun k => B.grad 0 f k y := by
  refine ⟨differentiable_grad hf y, ?_⟩
  obtain ⟨C, m, h⟩ := h
  refine ⟨C * ‖cutColumn B.N B.ε (B.len 0) y‖, m, mul_nonneg h.nonneg (norm_nonneg _), fun k k' => ?_⟩
  change |B.grad 0 f k y - B.grad 0 f k' y| ≤ _
  rw [grad_eq h.diff, grad_eq h.diff, ← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right (h.deriv_lip k k') (norm_nonneg _)).trans_eq ?_)
  ring

end Phi44Eps.Proofs.LowerStep
