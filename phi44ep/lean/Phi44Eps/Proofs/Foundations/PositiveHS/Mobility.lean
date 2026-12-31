module

public import Phi44Eps.Defs.P1b.FiniteDiffusion
import Phi44Eps.Proofs.Foundations.Resolvent.Graph
import Mathlib.Tactic.Linarith

/-!
# The resolvent depends only on the mobility

If `Aᵀ A = Bᵀ B` for invertible matrices, then `B = M A` with an orthogonal matrix `M`, the forms `∫ |A ∂F|² dμ` and `∫ |B ∂F|² dμ` agree, and so do the resolvents.
-/

open MeasureTheory
open scoped Matrix InnerProductSpace

namespace Phi44Eps.Proofs.PositiveHS

open Phi44Eps.Proofs.ResolventForm Phi44Eps.Proofs.Semigroup

variable {X : Type*} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)}

private theorem inner_orthogonal {M : Matrix X X ℝ} (hM : Mᵀ * M = 1) (V Z : Lp (EuclideanSpace ℝ X) 2 μ) : ⟪matMul μ M V, matMul μ M Z⟫_ℝ = ⟪V, Z⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_matMul M V, coeFn_matMul M Z] with φ h₁ h₂
  rw [h₁, h₂, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (M *ᵥ (Z φ).ofLp) ⬝ᵥ (M *ᵥ (V φ).ofLp) = (Z φ).ofLp ⬝ᵥ (V φ).ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]

public theorem diffusionResolvent_congr {A B : Matrix X X ℝ} (hA : IsUnit A.det) (hAB : Aᵀ * A = Bᵀ * B) {κ : ℝ} (hκ : 0 < κ) (f : Lp ℝ 2 μ) :
    diffusionResolvent A μ κ f = diffusionResolvent B μ κ f := by
  let M := B * A⁻¹
  have hAt : IsUnit (Aᵀ).det := by rwa [Matrix.det_transpose]
  have hMA : M * A = B := by simp only [M]; rw [mul_assoc, Matrix.nonsing_inv_mul A hA, mul_one]
  have hMB : Mᵀ * B = A := by
    simp only [M]
    rw [Matrix.transpose_mul, mul_assoc, ← hAB, Matrix.transpose_nonsing_inv, ← mul_assoc, Matrix.nonsing_inv_mul _ hAt, one_mul]
  have hM : Mᵀ * M = 1 := by
    have h : Mᵀ * M = Mᵀ * B * A⁻¹ := by simp only [M, mul_assoc]
    rw [h, hMB, Matrix.mul_nonsing_inv A hA]
  have hM' : M * Mᵀ = 1 := mul_eq_one_comm.1 hM
  -- the difference of the two solutions of the weak equation
  have h1 := flux_mem (μ := μ) A hκ f
  have h2 := flux_mem (μ := μ) B hκ f
  have h3 : WithLp.toLp 2 (resolventCLM A μ κ f, matMul μ M (flux A μ κ f)) ∈ formGraph B μ 1 := matMul_mem (by simp [hMA]) h1
  let d := resolventCLM B μ κ f - resolventCLM A μ κ f
  let Z := flux B μ κ f - matMul μ M (flux A μ κ f)
  have h4 : WithLp.toLp 2 (d, Z) ∈ formGraph B μ 1 := Submodule.sub_mem _ h2 h3
  have h5 : WithLp.toLp 2 (d, matMul μ Mᵀ Z) ∈ formGraph A μ 1 := matMul_mem (by simp [hMB]) h4
  have e1 := flux_inner B (κ := κ) f h4
  have e2 := flux_inner A (κ := κ) f h5
  have e3 : ⟪flux A μ κ f, matMul μ Mᵀ Z⟫_ℝ = ⟪matMul μ M (flux A μ κ f), Z⟫_ℝ := by
    rw [← inner_orthogonal hM (flux A μ κ f), matMul_mul, hM', matMul_one]
  have e4 : ‖Z‖ ^ 2 + κ * ‖d‖ ^ 2 = 0 := by
    have e5 : ⟪Z, Z⟫_ℝ = κ * ⟪f - resolventCLM B μ κ f, d⟫_ℝ - κ * ⟪f - resolventCLM A μ κ f, d⟫_ℝ := by
      rw [← e1, ← e2, e3, ← inner_sub_left]
    have e6 : ⟪f - resolventCLM B μ κ f, d⟫_ℝ - ⟪f - resolventCLM A μ κ f, d⟫_ℝ = -⟪d, d⟫_ℝ := by
      rw [← inner_sub_left, ← inner_neg_left]
      congr 1
      simp only [d]
      abel
    rw [← mul_sub, e6, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e5
    linarith only [e5]
  have h6 : κ * ‖d‖ ^ 2 = 0 := le_antisymm (by linarith only [e4, sq_nonneg ‖Z‖]) (mul_nonneg hκ.le (sq_nonneg _))
  have h7 : d = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_left hκ.ne'))
  exact (sub_eq_zero.1 h7).symm

end Phi44Eps.Proofs.PositiveHS
