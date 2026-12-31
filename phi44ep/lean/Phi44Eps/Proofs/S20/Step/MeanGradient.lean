module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.S20.Chain.Symbol
import Phi44Eps.Proofs.S20.Derivatives.MeanTerm
import Phi44Eps.Proofs.S20.Free.Law
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Reduction.Gradient
import Phi44Eps.Proofs.S20.Reduction.Inputs
import Phi44Eps.Proofs.S20.Reduction.Norms
import Phi44Eps.Proofs.S20.Tangent.Flow
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The gradient of `ℳ`

Paper `paper/phi44eps.tex`, line 9308: "For `ℳ` we test with `∇* v` as in Step 1 and use `|d_0⁻¹ D_0 ∇* v| ≤ C r_0⁻¹ |v|`." The second bound is `mean_dual_le`: the symbol of `D_0` is at most `d_0 e^{-r_0² X}`. The bound of `∇ℳ` holds for every value
of `h_0` (`sqGrad_termM_le`).
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerStep

open LowerIdentity LowerReduction LowerTangent

variable {B : LowerBlock}

/-- `∇ᵢ* z`. -/
private def dual (i : Fin 3) (z : B.Fld) : B.Fld := fun y => z (y - Pi.single i 1) - z y

private theorem dual_dot (i : Fin 3) (z f : B.Fld) : dual i z ⬝ᵥ f = z ⬝ᵥ torusDiff i f := by
  simp only [dotProduct, dual, torusDiff, sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : TorusSite B.N))]
  exact sum_congr rfl fun x _ => by rw [Equiv.coe_addRight, add_sub_cancel_right]

/-- `|d_0⁻¹ D_0 ∇ᵢ* z| ≤ r_0⁻¹ |z|`. -/
private theorem mean_dual_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (i : Fin 3) (z : B.Fld) : √(sqNorm (mean B (dual i z))) ≤ B.r₀⁻¹ * √(sqNorm z) := by
  have hd := LowerKernel.d_pos hε hε1 hr 0
  have hlen : B.len 0 = B.r₀ := B.len_zero
  let s : ℝ → ℝ := cutMultiplier B.ε (B.len 0)
  let A : B.Mat := LowerChainPath.op B.N s
  have hA : Matrix.circulant (torusCutKernel B.N B.ε (B.len 0)) = A :=
    congrArg Matrix.circulant (funext fun x => LowerKernel.torusCutKernel_eq hε.le hε1 (B.len_pos hr 0) x)
  have hAt : Aᵀ = A := LowerChainPath.op_transpose s
  set u : B.Fld := A *ᵥ dual i z with hu
  have h1 : sqNorm u = z ⬝ᵥ torusDiff i (A *ᵥ u) := by
    rw [← dual_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt]
    exact sum_congr rfl fun x _ => sq (u x)
  have h2 : sqNorm (torusDiff i (A *ᵥ u)) ≤ (B.d 0 * B.r₀⁻¹) ^ 2 * sqNorm u := by
    have h3 : sqNorm (torusDiff i (A *ᵥ u)) ≤ ∑ j : Fin 3, ∑ y, torusDiff j (A *ᵥ u) y ^ 2 :=
      single_le_sum (f := fun j => ∑ y, torusDiff j (A *ᵥ u) y ^ 2) (fun j _ => sum_nonneg fun y _ => sq_nonneg _) (mem_univ i)
    refine h3.trans ?_
    rw [LowerChainPath.sum_sq_diff]
    have h4 : (A *ᵥ u) ⬝ᵥ (LowerChainPath.op B.N (fun X => X) *ᵥ (A *ᵥ u)) = u ⬝ᵥ (LowerChainPath.op B.N (fun X => s X * (X * s X)) *ᵥ u) := by
      rw [← LowerChainPath.op_mul, ← LowerChainPath.op_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u, ← Matrix.mulVec_transpose]
      change _ = (Aᵀ *ᵥ u) ⬝ᵥ _
      rw [hAt]
    have h5 : u ⬝ᵥ (LowerChainPath.op B.N (fun _ => (B.d 0 * B.r₀⁻¹) ^ 2 * 1) *ᵥ u) = (B.d 0 * B.r₀⁻¹) ^ 2 * sqNorm u := by
      rw [LowerChainPath.form_const_mul, LowerChainPath.op_one, Matrix.one_mulVec]
      exact congrArg _ (sum_congr rfl fun x _ => (sq (u x)).symm)
    rw [h4, ← h5]
    refine LowerChainPath.form_mono (fun X hX => ?_) u
    have h6 : s X ≤ B.d 0 * Real.exp (-(B.r₀ ^ 2 * X)) := by
      rw [← hlen]
      exact FreeField.cutMultiplier_le hε.le (by linarith : B.ε < 1) (B.len_pos hr 0) hX
    have h7 : 0 < s X := LowerKernel.cutMultiplier_pos hε.le hε1 (B.len_pos hr 0) hX
    have h8 : B.r₀ ^ 2 * X * Real.exp (-(B.r₀ ^ 2 * X)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (B.r₀ ^ 2 * X)]
    have h9 : Real.exp (-(B.r₀ ^ 2 * X)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    calc s X * (X * s X) ≤ B.d 0 * Real.exp (-(B.r₀ ^ 2 * X)) * (X * (B.d 0 * Real.exp (-(B.r₀ ^ 2 * X)))) := by gcongr
      _ = B.d 0 ^ 2 * (B.r₀⁻¹) ^ 2 * (B.r₀ ^ 2 * X * Real.exp (-(B.r₀ ^ 2 * X))) * Real.exp (-(B.r₀ ^ 2 * X)) := by field_simp
      _ ≤ B.d 0 ^ 2 * (B.r₀⁻¹) ^ 2 * 1 * 1 := by gcongr
      _ = _ := by ring
  have h3 : √(sqNorm u) ≤ B.d 0 * B.r₀⁻¹ * √(sqNorm z) := by
    have h4 : √(sqNorm (torusDiff i (A *ᵥ u))) ≤ B.d 0 * B.r₀⁻¹ * √(sqNorm u) := by
      refine (Real.sqrt_le_sqrt h2).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h5 : √(sqNorm u) * √(sqNorm u) ≤ B.d 0 * B.r₀⁻¹ * √(sqNorm z) * √(sqNorm u) := by
      rw [Real.mul_self_sqrt (sqNorm_nonneg u)]
      calc sqNorm u ≤ √(sqNorm z) * √(sqNorm (torusDiff i (A *ᵥ u))) := by
            rw [h1]
            exact (le_abs_self _).trans (abs_sum_mul_le z _)
        _ ≤ √(sqNorm z) * (B.d 0 * B.r₀⁻¹ * √(sqNorm u)) := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
        _ = _ := by ring
    rcases (Real.sqrt_nonneg (sqNorm u)).eq_or_lt with h | h
    · rw [← h]; positivity
    · exact le_of_mul_le_mul_right h5 h
  have h4 : √(sqNorm (mean B (dual i z))) = (B.d 0)⁻¹ * √(sqNorm u) := by
    have h5 : sqNorm (mean B (dual i z)) = ((B.d 0)⁻¹) ^ 2 * sqNorm u := by
      rw [mean, hA]
      simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]
      rfl
    rw [h5, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.2 hd).le]
  rw [h4]
  calc _ ≤ (B.d 0)⁻¹ * (B.d 0 * B.r₀⁻¹ * √(sqNorm z)) := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hd).le
    _ = _ := by field_simp

private theorem integral_rate_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) : ∫ t in (0 : ℝ)..B.last, (Real.exp (-(B.α * (t - 0))) + B.ε) ≤ 2 := by
  have hl := last_nonneg (B := B) hε
  have hα := LowerKernel.alpha_bounds hε hε1
  have h1 : ∫ t in (0 : ℝ)..B.last, Real.exp (-B.α * t) = (-B.α)⁻¹ • (Real.exp (-B.α * B.last) - Real.exp (-B.α * 0)) := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (by linarith : -B.α ≠ 0), integral_exp]
  have h2 : ∫ t in (0 : ℝ)..B.last, Real.exp (-B.α * t) ≤ 1 := by
    rw [h1, mul_zero, Real.exp_zero, smul_eq_mul, inv_neg, neg_mul, ← mul_neg, neg_sub]
    exact (mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) (by linarith [Real.exp_pos (-B.α * B.last)] : 1 - Real.exp (-B.α * B.last) ≤ 1)
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))) zero_le_one).trans_eq (one_mul 1)
  have h3 (t : ℝ) : Real.exp (-(B.α * (t - 0))) + B.ε = Real.exp (-B.α * t) + B.ε := by rw [sub_zero, neg_mul]
  simp only [h3]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun t : ℝ => Real.exp (-B.α * t)).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  linarith [CoarseDeriv.mul_last_le hε hε1, mul_comm B.last B.ε]

/-- **The bound for `∇ℳ`** for every value of `h_0`. -/
theorem sqGrad_termM_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {D : ℝ} (hD : 0 ≤ D)
    (hresp : ∀ t : ℝ, 0 ≤ t → t ≤ B.last → ∀ k a v : B.Fld, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P →
      ∀ T : Ω → ℝ → B.Mat, (∀ᵐ ω ∂P, B.IsTangentFlow (B.path H ω) 0 (T ω)) →
        let Y : Ω → ℝ := fun ω => ∑ x, |a x| * (B.σ t * B.u t (B.path H ω t) x ^ 2) * |((B.mat (B.symF t) * T ω t) *ᵥ v) x|
        Integrable Y P ∧ ∫ ω, Y ω ∂P ≤ D * B.ε * (Real.exp (-(B.α * (t - 0))) + B.ε) * √(∑ x, a x ^ 2 * B.ρ 0 k x ^ 20) * √(sqNorm v))
    (hσ : ∀ t ∈ Set.Icc 0 B.last, 0 ≤ B.σ t) (F : B.Fld → ℝ) (k : B.Fld) :
    B.sqGrad (B.termM F k) ≤ 3 * ((2 * D * B.ε * B.r₀⁻¹) ^ 2 * ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20) := by
  have hl := last_nonneg (B := B) hε
  set S := ∑ x, B.wbar F k x ^ 2 * B.ρ 0 k x ^ 20 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) ((by decide : Even 20).pow_nonneg _)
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
  have key (i : Fin 3) : sqNorm (torusDiff i (B.termM F k)) ≤ (2 * D * B.ε * B.r₀⁻¹) ^ 2 * S := by
    set z := torusDiff i (B.termM F k) with hz
    obtain ⟨-, -, h3⟩ := gradient_formula hε hε1 hr hg hch hT' (B.wbar F k) (dual i z)
    have h4 (t : ℝ) (ht : t ∈ Set.Ioc 0 B.last) : ‖∫ ω, ∑ x, B.wbar F k x * (B.σ t * B.u t (B.path H ω t) x ^ 2) * ((B.mat (B.symF t) * T ω t) *ᵥ mean B (dual i z)) x ∂P‖ ≤
        D * B.ε * √S * (B.r₀⁻¹ * √(sqNorm z)) * (Real.exp (-(B.α * (t - 0))) + B.ε) := by
      obtain ⟨h5, h6⟩ := hresp t ht.1.le ht.2 k (B.wbar F k) (mean B (dual i z)) Ω P φ H hch T hT'
      refine (norm_integral_le_of_norm_le h5 (.of_forall fun ω => ?_)).trans (h6.trans ?_)
      · rw [Real.norm_eq_abs]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (hσ t (Set.Ioc_subset_Icc_self ht)) (sq_nonneg _))]
      · have h7 : 0 ≤ D * B.ε * (Real.exp (-(B.α * (t - 0))) + B.ε) * √S := by positivity
        exact (mul_le_mul_of_nonneg_left (mean_dual_le hε hε1 hr i z) h7).trans_eq (by ring)
    have h5 : |∫ t in (0 : ℝ)..B.last, ∫ ω, ∑ x, B.wbar F k x * (B.σ t * B.u t (B.path H ω t) x ^ 2) * ((B.mat (B.symF t) * T ω t) *ᵥ mean B (dual i z)) x ∂P| ≤
        D * B.ε * √S * (B.r₀⁻¹ * √(sqNorm z)) * 2 := by
      have hc : Continuous fun t : ℝ => D * B.ε * √S * (B.r₀⁻¹ * √(sqNorm z)) * (Real.exp (-(B.α * (t - 0))) + B.ε) := by fun_prop
      refine (intervalIntegral.norm_integral_le_of_norm_le hl (.of_forall fun t ht => h4 t ht) (hc.intervalIntegrable _ _)).trans ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_rate_le hε hε1) (by positivity)
    have h6 : sqNorm z = dual i z ⬝ᵥ B.termM F k := by
      rw [dual_dot]
      exact sum_congr rfl fun x _ => sq (z x)
    have h7 : √(sqNorm z) * √(sqNorm z) ≤ 2 * D * B.ε * B.r₀⁻¹ * √S * √(sqNorm z) := by
      rw [Real.mul_self_sqrt (sqNorm_nonneg z)]
      nth_rewrite 1 [h6]
      refine (le_abs_self _).trans ((congrArg abs h3).trans_le ?_)
      rw [abs_neg]
      exact h5.trans_eq (by ring)
    have h8 : √(sqNorm z) ≤ 2 * D * B.ε * B.r₀⁻¹ * √S := by
      rcases (Real.sqrt_nonneg (sqNorm z)).eq_or_lt with h | h
      · rw [← h]; positivity
      · exact le_of_mul_le_mul_right h7 h
    calc sqNorm z = √(sqNorm z) ^ 2 := (Real.sq_sqrt (sqNorm_nonneg z)).symm
      _ ≤ (2 * D * B.ε * B.r₀⁻¹ * √S) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h8 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hS0]
  rw [LowerBlock.sqGrad, Fin.sum_univ_three]
  linarith [key 0, key 1, key 2]

end Phi44Eps.Proofs.LowerStep
