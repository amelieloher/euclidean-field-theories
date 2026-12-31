module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Tangent.Flow
import Phi44Eps.Proofs.S20.Tangent.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Expansion around the free flow

Paper `paper/phi44eps.tex`, e.lower.duhamel (line 8921). The target is `tangentFlowExpansion`. By e.lower.U0, `∂_τ 𝒰⁰_{τ,t} = 𝒰⁰_{τ,t} (α - α e^{r_τ²Δ} d_τ G_τ⁰)`. So
`∂_τ (𝒰⁰_{τ,t} 𝒰_{s,τ}) = -α 𝒰⁰_{τ,t} e^{r_τ²Δ} (Θ_τ + Θ_τ⁰) 𝒰_{s,τ}`, and the integral over `[s,t]` is the formula without `f_t`. The formula with `f_t` is its product with the matrix `f_t`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace LowerTangent

variable {B : LowerBlock}

theorem mat_mul (S T : ℝ → ℝ) : B.mat S * B.mat T = B.mat (S * T) := (torusFunctionalCalculus B.N).1 S T

theorem mat_congr {S T : ℝ → ℝ} (h : ∀ X, 0 ≤ X → S X = T X) : B.mat S = B.mat T := by rw [LowerBlock.mat, LowerBlock.mat, LowerKernel.op_congr B h]

theorem mat_one : B.mat (fun _ => 1) = 1 := by
  ext x y
  rw [LowerBlock.mat, Matrix.circulant_apply, LowerBlock.op, LowerKernel.torusLaplaceKernel_one, Matrix.one_apply]
  simp only [sub_eq_zero]

/-- The derivative of the free flow in the first level. -/
private theorem hasDerivAt_symU_left (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (t τ : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    HasDerivAt (fun τ => B.symU τ t X) (B.α * B.symU τ t X - B.α * (B.symU τ t X * B.symHeat τ X * (B.d τ * B.symG τ X))) τ := by
  have h1 : HasDerivAt (fun τ => Real.exp (-(B.α * (t - τ)))) (Real.exp (-(B.α * (t - τ))) * -(B.α * -1)) τ :=
    ((((hasDerivAt_id τ).const_sub t).const_mul B.α).neg).exp
  refine ((h1.mul_const (B.symA X + B.symD t X)).mul (LowerKernel.hasDerivAt_symG hε hε1 hr τ hX)).congr_deriv ?_
  simp only [LowerBlock.symU]
  ring

/-- The coefficient of the equation is `α e^{r_τ²Δ} d_τ G_τ(h_τ)`. -/
private theorem coeff_eq (p : ℝ → B.Fld) (τ : ℝ) :
    coeff B p τ = B.α • (B.mat (B.symHeat τ) * (B.d τ • (Matrix.of (fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len τ) (p τ))) : B.Mat))) := by
  ext x y
  have h1 (z : TorusSite B.N) : B.op (B.symHeat τ) z = torusSmoothingKernel B.N (B.len τ) z := by
    simp only [LowerBlock.op, torusSmoothingKernel, torusHeatKernel]
    congr 1
    funext X
    rw [LowerBlock.symHeat, neg_mul]
  simp only [coeff, chainResponse, Matrix.smul_apply, Matrix.mul_apply, LowerBlock.mat, Matrix.circulant_apply, h1, smul_eq_mul, Finset.mul_sum, LowerBlock.α, LowerBlock.d, Matrix.of_apply]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- `Θ_τ + Θ_τ⁰ = d_τ G_τ⁰ - d_τ G_τ(h_τ)`. -/
private theorem theta_eq (p : ℝ → B.Fld) (τ : ℝ) : B.theta τ (p τ) + B.thetaFree τ =
    B.d τ • B.mat (B.symG τ) - B.d τ • (Matrix.of (fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len τ) (p τ))) : B.Mat) := by
  ext x y
  rw [B.theta_add_thetaFree, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_sub, Matrix.of_apply]

private theorem hasDerivAt_mat (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (t τ : ℝ) (x y : TorusSite B.N) :
    HasDerivAt (fun τ => B.mat (B.symU τ t) x y)
      ((B.α • B.mat (B.symU τ t) - B.α • (B.mat (B.symU τ t * B.symHeat τ) * (B.d τ • B.mat (B.symG τ)))) x y) τ := by
  refine (LowerKernel.hasDerivAt_torusLaplaceKernel (fun X hX => hasDerivAt_symU_left hε hε1 hr t τ hX) (x - y)).congr_deriv ?_
  rw [LowerKernel.torusLaplaceKernel_sub, LowerKernel.torusLaplaceKernel_const_mul, LowerKernel.torusLaplaceKernel_const_mul, Matrix.mul_smul, mat_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  congr 2
  rw [show (fun X => B.symU τ t X * B.symHeat τ X * (B.d τ * B.symG τ X)) = fun X => B.d τ * ((B.symU τ t * B.symHeat τ * B.symG τ) X) from
    funext fun X => by simp only [Pi.mul_apply]; ring, LowerKernel.torusLaplaceKernel_const_mul]
  rfl

/-- **The expansion without `f_t`**, for matrices, with the continuity of the integrand. -/
theorem expansion (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {s : ℝ} {p : ℝ → B.Fld} (hp : ContinuousOn p (Ici s)) {U : ℝ → B.Mat}
    (hU : B.IsTangentFlow p s U) {t : ℝ} (ht : s ≤ t) :
    (∀ x y, ContinuousOn (fun τ => (B.mat (B.symU τ t * B.symHeat τ) * (B.theta τ (p τ) + B.thetaFree τ) * U τ) x y) (Icc s t)) ∧
    ∀ x y, U t x y = B.mat (B.symU s t) x y - B.α * ∫ τ in s..t, (B.mat (B.symU τ t * B.symHeat τ) * (B.theta τ (p τ) + B.thetaFree τ) * U τ) x y := by
  have hM := continuousOn_coeff hε.le hε1 hg hr hp
  have hU' := isTangentFlow_iff.1 hU
  have hUc := hU'.continuousOn_matrix
  set W : ℝ → B.Mat := fun τ => B.mat (B.symU τ t) with hW
  set Q : ℝ → B.Mat := fun τ => B.mat (B.symU τ t * B.symHeat τ) * (B.theta τ (p τ) + B.thetaFree τ) * U τ with hQ
  have hα : B.α ≠ 0 := by have := (LowerKernel.alpha_bounds hε hε1).1; positivity
  -- `α Q` in terms of continuous matrices
  have hQ1 (τ : ℝ) : B.α • Q τ = B.α • (B.mat (B.symU τ t * B.symHeat τ) * (B.d τ • B.mat (B.symG τ)) * U τ) - W τ * coeff B p τ * U τ := by
    simp only [hQ, hW, theta_eq, coeff_eq, ← mat_mul (B.symU τ t) (B.symHeat τ), Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hWc : Continuous W := continuous_pi fun x => continuous_pi fun y => continuous_iff_continuousAt.2 fun τ => (hasDerivAt_mat hε hε1 hr t τ x y).continuousAt
  have hS (S : ℝ → ℝ → ℝ) (hS : ∀ X, 0 ≤ X → Continuous fun τ => S τ X) : Continuous fun τ => B.mat (S τ) := by
    refine continuous_pi fun x => continuous_pi fun y => ?_
    simp only [LowerBlock.mat, Matrix.circulant_apply, LowerBlock.op, torusLaplaceKernel]
    exact continuous_const.mul (continuous_finsetSum _ fun k _ => (hS _ (Fourier.lapSymbol_nonneg _)).mul continuous_const)
  have hGc : Continuous fun τ => B.mat (B.symG τ) := hS _ fun X hX => continuous_iff_continuousAt.2 fun τ => (LowerKernel.hasDerivAt_symG hε hε1 hr τ hX).continuousAt
  have hdc : Continuous B.d := continuous_iff_continuousAt.2 fun τ => (LowerKernel.hasDerivAt_d hε hε1 hr τ).continuousAt
  have hHc : Continuous fun τ => B.mat (B.symHeat τ) := hS _ fun X _ => by
    unfold LowerBlock.symHeat LowerBlock.len
    fun_prop
  have hαQ : ContinuousOn (fun τ => B.α • Q τ) (Ici s) := by
    simp only [hQ1, ← mat_mul]
    exact (((((hWc.mul hHc).mul (hdc.smul hGc)).continuousOn).mul hUc).const_smul B.α).sub ((hWc.continuousOn.mul hM).mul hUc)
  have hQc : ContinuousOn Q (Ici s) := by
    refine (hαQ.const_smul B.α⁻¹).congr fun τ _ => ?_
    change Q τ = B.α⁻¹ • B.α • Q τ
    rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
  have hQe (x y : TorusSite B.N) : ContinuousOn (fun τ => Q τ x y) (Icc s t) := (continuousOn_entry hQc x y).mono Icc_subset_Ici_self
  refine ⟨hQe, fun x y => ?_⟩
  have hd (τ : ℝ) (hτ : τ ∈ Ioo s t) : HasDerivAt (fun τ => (W τ * U τ) x y) (-(B.α * Q τ x y)) τ := by
    simp only [Matrix.mul_apply]
    refine (HasDerivAt.fun_sum fun z (_ : z ∈ Finset.univ) => (hasDerivAt_mat hε hε1 hr t τ x z).mul (hU'.hasDerivAt hM hτ.1 z y)).congr_deriv ?_
    rw [Finset.sum_add_distrib, ← Matrix.mul_apply, ← Matrix.mul_apply (M := W τ), ← Matrix.add_apply, show B.α * Q τ x y = (B.α • Q τ) x y from rfl, hQ1, ← Matrix.neg_apply]
    simp only [hW, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, neg_smul, Matrix.mul_neg, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply]
    ring
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht ((continuousOn_entry (hWc.continuousOn.mul hUc) x y).mono Icc_subset_Ici_self) hd
    (by have h2 := ((hQe x y).const_smul B.α).neg; rw [← uIcc_of_le ht] at h2; exact h2.intervalIntegrable)
  change _ = (W t * U t) x y - (W s * U s) x y at h1
  have hWt : W t = 1 := (mat_congr fun X hX => LowerKernel.symU_self hε hε1 hr t hX).trans mat_one
  rw [hWt, hU'.start, Matrix.one_mul, Matrix.mul_one, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
  linarith

end LowerTangent

open LowerTangent

/-- **Expansion around the free flow** (`Phi44Eps.TangentFlowExpansion.Stmt`, e.lower.duhamel, line 8921). -/
theorem tangentFlowExpansion : Phi44Eps.TangentFlowExpansion.Stmt := by
  intro B hε hε1 hg hr s p hp U hU t ht x y
  obtain ⟨hc, he⟩ := expansion hε hε1 hg hr hp hU ht
  refine ⟨?_, he x y⟩
  have hi (x y : TorusSite B.N) : IntervalIntegrable (fun τ => (B.mat (B.symU τ t * B.symHeat τ) * (B.theta τ (p τ) + B.thetaFree τ) * U τ) x y) volume s t :=
    ((hc x y).mono (by rw [uIcc_of_le ht])).intervalIntegrable
  have h1 (τ : ℝ) : (B.mat (B.symKer τ t) * (B.theta τ (p τ) + B.thetaFree τ) * U τ) x y =
      ∑ z, B.mat (B.symF t) x z * (B.mat (B.symU τ t * B.symHeat τ) * (B.theta τ (p τ) + B.thetaFree τ) * U τ) z y := by
    have h2 : B.mat (B.symKer τ t) = B.mat (B.symF t) * B.mat (B.symU τ t * B.symHeat τ) := by
      rw [mat_mul]
      exact mat_congr fun X _ => by simp only [LowerBlock.symKer, Pi.mul_apply, mul_assoc]
    rw [h2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, ← Matrix.mul_assoc]
  simp only [h1]
  rw [intervalIntegral.integral_finsetSum fun z _ => (hi z y).const_mul _, ← mat_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [intervalIntegral.integral_const_mul, he z y]
  ring

end Phi44Eps.Proofs
