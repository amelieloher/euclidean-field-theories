module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.S20.Derivatives.Smooth
import Phi44Eps.Proofs.S20.Free.Law
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.CutSize
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Smoothing.Translation
import Phi44Eps.Proofs.S20.Tangent.Flow
import Phi44Eps.Proofs.S20.Tangent.Push
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The term `ℳ`

Paper `paper/phi44eps.tex`, e.lower.MR, line 9276. For every value `k` of `h_0` the number `|ℳ|²` is `∑ₓ w̄(x) ⟨v, ∂ψ̄(x)⟩` with `v = ℳ`. By the push formula and Lemma 20.7 (the hypothesis `hresp`) it is at most `C ε ∫ (e^{-αt} + ε) dt (∑ₓ w̄(x)² ρ_0(x)^{20})^{1/2} |v|`.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerIdentity LowerTangent

variable {B : LowerBlock}

/-- `ε K ≤ 2`. -/
theorem mul_last_le (h0 : 0 < B.ε) (h1 : B.ε ≤ 1 / 5) : B.ε * B.last ≤ 1 := by
  have h2 : (B.K : ℝ) ≤ B.ε ^ (-(1 / 2) : ℝ) + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg h0.le _)).le
  have h3 : B.ε * B.ε ^ (-(1 / 2) : ℝ) ≤ 1 := by
    nth_rewrite 1 [← Real.rpow_one B.ε]
    rw [← Real.rpow_add h0]
    exact Real.rpow_le_one h0.le (by linarith) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (?_ : B.last ≤ B.ε ^ (-(1 / 2) : ℝ)) h0.le).trans h3
  rw [LowerBlock.last]
  linarith

private theorem integral_rate_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) : ∫ t in Set.Ioc 0 B.last, (Real.exp (-(B.α * (t - 0))) + B.ε) ≤ 2 := by
  have hl := last_nonneg (B := B) hε
  have hα : 0 < B.α := by unfold LowerBlock.α alphaExp; positivity
  have hα1 : 1 ≤ B.α := by unfold LowerBlock.α alphaExp; linarith
  have h1 : ∫ t in (0 : ℝ)..B.last, Real.exp (-B.α * t) = (-B.α)⁻¹ • (Real.exp (-B.α * B.last) - Real.exp (-B.α * 0)) := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (neg_ne_zero.2 hα.ne'), integral_exp]
  have h2 : ∫ t in (0 : ℝ)..B.last, Real.exp (-B.α * t) ≤ 1 := by
    rw [h1, mul_zero, Real.exp_zero, smul_eq_mul, inv_neg, neg_mul, ← mul_neg, neg_sub]
    exact (mul_le_mul (inv_le_one_of_one_le₀ hα1) (by linarith [Real.exp_pos (-B.α * B.last)] : 1 - Real.exp (-B.α * B.last) ≤ 1) (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))) zero_le_one).trans_eq (one_mul 1)
  have h3 (t : ℝ) : Real.exp (-(B.α * (t - 0))) + B.ε = Real.exp (-B.α * t) + B.ε := by rw [sub_zero, neg_mul]
  simp only [h3]
  rw [← intervalIntegral.integral_of_le hl, intervalIntegral.integral_add ((by fun_prop : Continuous fun t : ℝ => Real.exp (-B.α * t)).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  linarith [mul_last_le hε hε1, mul_comm B.last B.ε]

/-- `|d_0⁻¹ D_0 v| ≤ |v|`. -/
private theorem dir_norm_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (h1 : 1 ≤ B.len 0) (v : B.Fld) :
    √(sqNorm ((B.d 0)⁻¹ • ∑ y, v y • cutColumn B.N B.ε (B.len 0) y)) ≤ √(sqNorm v) := by
  have hd := LowerKernel.d_pos hε hε1 hr 0
  obtain ⟨_, -, h⟩ := cutKernelSize
  obtain ⟨h2, h3, -, -⟩ := h B.N B.ε ⟨hε.le, hε1⟩ (B.len 0) h1
  have e : (B.d 0)⁻¹ • ∑ y, v y • cutColumn B.N B.ε (B.len 0) y = Matrix.circulant (fun x => (B.d 0)⁻¹ * torusCutKernel B.N B.ε (B.len 0) x) *ᵥ v := by
    funext z
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.circulant_apply, cutColumn, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  rw [e]
  refine (LowerSmoothing.conv_norm_le _ v).trans_eq ?_
  have h4 : ∑ x, |(B.d 0)⁻¹ * torusCutKernel B.N B.ε (B.len 0) x| = 1 := by
    rw [sum_congr rfl fun x _ => abs_of_nonneg (mul_nonneg (inv_nonneg.2 hd.le) (h2 x)), ← mul_sum, h3]
    exact inv_mul_cancel₀ hd.ne'
  rw [h4, one_mul]

/-- **The bound for `ℳ`** for every value of `h_0`. -/
theorem sqNorm_termM_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) (h1 : 1 ≤ B.len 0) {D : ℝ} (hD : 0 ≤ D)
    (hresp : ∀ t : ℝ, 0 ≤ t → t ≤ B.last → ∀ k a v : B.Fld, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P →
      ∀ T : Ω → ℝ → B.Mat, (∀ᵐ ω ∂P, B.IsTangentFlow (B.path H ω) 0 (T ω)) →
        let Y : Ω → ℝ := fun ω => ∑ x, |a x| * (B.σ t * B.u t (B.path H ω t) x ^ 2) * |((B.mat (B.symF t) * T ω t) *ᵥ v) x|
        Integrable Y P ∧ ∫ ω, Y ω ∂P ≤ D * B.ε * (Real.exp (-(B.α * (t - 0))) + B.ε) * √(∑ x, a x ^ 2 * B.ρ 0 k x ^ 20) * √(sqNorm v))
    (hσ : ∀ t ∈ Set.Icc 0 B.last, 0 ≤ B.σ t) (F : B.Fld → ℝ) (k : B.Fld) : sqNorm (B.termM F k) ≤ (2 * D * B.ε) ^ 2 * ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20 := by
  have hl := last_nonneg (B := B) hε
  set v := B.termM F k with hv
  set S := ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20 with hS
  set q : B.Fld := ∑ y, v y • cutColumn B.N B.ε (B.len 0) y with hq
  have hd (x : TorusSite B.N) : Differentiable ℝ fun k => B.psiBar k x := (contDiff_psiBar hε hε1 hg hr x).differentiable two_ne_zero
  let f : TorusSite B.N → ℝ → ℝ := fun x t => fderiv ℝ (fun k => ∫ k', B.σ t * B.u t k' x ^ 3 ∂B.stepLaw 0 t k) k q
  have hf (x : TorusSite B.N) := fderiv_psiBar hε hε1 hg hr x k q
  have hfi (x : TorusSite B.N) : IntegrableOn (f x) (Set.Ioc 0 B.last) := (hf x).1
  -- the square of the norm
  have e1 : sqNorm v = -(1 / 3) * ∫ t in Set.Ioc 0 B.last, ∑ x, B.wbar F k x * f x t := by
    have e2 : sqNorm v = ∑ y, ∑ x, v y * (B.wbar F k x * fderiv ℝ (fun k => B.psiBar k x) k (cutColumn B.N B.ε (B.len 0) y)) := by
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_sum, sq]
      refine congrArg (v y * ·) ?_
      exact sum_congr rfl fun x _ => congrArg (B.wbar F k x * ·) (grad_eq (hd x) 0 k y)
    rw [e2, sum_comm, integral_finsetSum _ fun x _ => (hfi x).const_mul _, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, mul_left_comm, ← (hf x).2, hq, map_sum, mul_sum]
    exact sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul]; ring
  -- one level
  have hb : IsChainBase (ENNReal.ofReal (B.len 0)) k := ⟨ENNReal.ofReal_pos.2 (B.len_pos hr 0), fun e => absurd e ENNReal.ofReal_ne_top⟩
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam _ k hε.le hε1 hg hb
  replace hch : B.IsChainFrom 0 k φ H P := hch
  obtain ⟨_, -, hrep⟩ := LowerFree.exists_representation hε hε1 hg hr hch
  have hex : ∀ ω, ∃ U : ℝ → B.Mat, ContinuousOn (B.path H ω) (Set.Ici 0) → B.IsTangentFlow (B.path H ω) 0 U := fun ω => by
    by_cases hc : ContinuousOn (B.path H ω) (Set.Ici 0)
    · obtain ⟨U, hU⟩ := exists_solves (continuousOn_coeff hε.le hε1 hg hr hc) (-B.α)
      exact ⟨U, fun _ => isTangentFlow_iff.2 hU⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose T hT using hex
  have hT' : ∀ᵐ ω ∂P, B.IsTangentFlow (B.path H ω) 0 (T ω) := hrep.mono fun ω hω => hT ω hω.1
  have h2 (t : ℝ) (ht : t ∈ Set.Ioc 0 B.last) : |∑ x, B.wbar F k x * f x t| ≤ 3 * (D * B.ε * √S * √(sqNorm v)) * (Real.exp (-(B.α * (t - 0))) + B.ε) := by
    have hp (x : TorusSite B.N) := pushFormula B hε hε1 hg hr 0 t ht.1.le k Ω P φ H hch T hT' x q
    obtain ⟨h3, h4⟩ := hresp t ht.1.le ht.2 k (B.wbar F k) ((B.d 0)⁻¹ • q) Ω P φ H hch T hT'
    have e3 : ∑ x, B.wbar F k x * f x t = 3 * ∫ ω, ∑ x, B.wbar F k x * (B.σ t * B.u t (B.path H ω t) x ^ 2 * ((B.mat (B.symF t) * T ω t) *ᵥ ((B.d 0)⁻¹ • q)) x) ∂P := by
      rw [integral_finsetSum _ fun x _ => (hp x).2.1.const_mul _, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [integral_const_mul, mul_left_comm]
      exact congrArg (B.wbar F k x * ·) (hp x).2.2
    have h5' (ω : Ω) : ‖∑ x, B.wbar F k x * (B.σ t * B.u t (B.path H ω t) x ^ 2 * ((B.mat (B.symF t) * T ω t) *ᵥ ((B.d 0)⁻¹ • q)) x)‖ ≤
        ∑ x, |B.wbar F k x| * (B.σ t * B.u t (B.path H ω t) x ^ 2) * |((B.mat (B.symF t) * T ω t) *ᵥ ((B.d 0)⁻¹ • q)) x| := by
      rw [Real.norm_eq_abs]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (hσ t (Set.Ioc_subset_Icc_self ht)) (sq_nonneg _)), ← mul_assoc]
    have h5 := norm_integral_le_of_norm_le h3 (.of_forall h5')
    rw [Real.norm_eq_abs] at h5
    rw [e3, abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3), mul_assoc 3]
    refine mul_le_mul_of_nonneg_left (h5.trans (h4.trans ?_)) three_pos.le
    have h6 := dir_norm_le hε hε1 hr h1 v
    have h7 : 0 ≤ D * B.ε * (Real.exp (-(B.α * (t - 0))) + B.ε) * √S := by positivity
    exact (mul_le_mul_of_nonneg_left h6 h7).trans_eq (by ring)
  -- the integral over the levels
  have h8 : |∫ t in Set.Ioc 0 B.last, ∑ x, B.wbar F k x * f x t| ≤ 3 * (D * B.ε * √S * √(sqNorm v)) * 2 := by
    have hc : Continuous fun t : ℝ => 3 * (D * B.ε * √S * √(sqNorm v)) * (Real.exp (-(B.α * (t - 0))) + B.ε) := by fun_prop
    refine (norm_integral_le_of_norm_le (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (Real.norm_eq_abs _).trans_le (h2 t ht))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_rate_le hε hε1) (by positivity)
  have hS0 : 0 ≤ S := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) ((by decide : Even 20).pow_nonneg _)
  have hv0 : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _
  have h9 : sqNorm v ≤ 2 * D * B.ε * √S * √(sqNorm v) := by
    have h10 : sqNorm v ≤ 1 / 3 * |∫ t in Set.Ioc 0 B.last, ∑ x, B.wbar F k x * f x t| := by
      nth_rewrite 1 [e1]
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    linarith
  have h11 : √(sqNorm v) ≤ 2 * D * B.ε * √S := by
    rcases (Real.sqrt_nonneg (sqNorm v)).eq_or_lt with h | h
    · rw [← h]
      positivity
    · refine le_of_mul_le_mul_right ?_ h
      rwa [Real.mul_self_sqrt hv0]
  calc sqNorm v = √(sqNorm v) ^ 2 := (Real.sq_sqrt hv0).symm
    _ ≤ (2 * D * B.ε * √S) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h11 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hS0]

end Phi44Eps.Proofs.CoarseDeriv
