module

public import Phi44Eps.Proofs.Foundations.Reversible.Energy.Potential
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Compact cutoffs for the scalar diffusion

Cutoffs which justify the integrations by parts and the closure of the form.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open Set Metric Filter InnerProductSpace
open scoped Gradient NNReal Topology ContDiff

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem semigroupGradient_product {f g : E → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : E) :
    ∇ (fun y => f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul, toDual_gradient, toDual_gradient]
  exact ((hf x).hasFDerivAt.mul (hg x).hasFDerivAt)

omit [FiniteDimensional ℝ E] in
private theorem semigroupGradient_scale {f : E → ℝ} (hf : Differentiable ℝ f)
    (r : ℝ) (x : E) : ∇ (fun y => f (r • y)) x = r • ∇ f (r • x) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
  have h := (hf (r • x)).hasFDerivAt.comp x
    ((r • ContinuousLinearMap.id ℝ E).hasFDerivAt)
  have he : r • fderiv ℝ f (r • x) =
      (fderiv ℝ f (r • x)).comp (r • ContinuousLinearMap.id ℝ E) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rw [he]
  exact h

theorem semigroupCompactCutoffs :
    ∃ χ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n)) ∧
      (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∃ D : ℝ, 0 ≤ D ∧ ∀ n x, ‖∇ (χ n) x‖ ≤ D) ∧
      ∀ (n : ℕ) x, ‖x‖ < (n : ℝ) + 1 → χ n =ᶠ[𝓝 x] fun _ => 1 := by
  let ψ : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let χ (n : ℕ) (x : E) := ψ (r n • x)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₁ (n : ℕ) : r n ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hψ₁ : ContDiff ℝ 1 (ψ : E → ℝ) := ψ.contDiff
  have hψg : HasCompactSupport (∇ (ψ : E → ℝ)) :=
    (ψ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left (map_zero (toDual ℝ E).symm)
  obtain ⟨D, hD⟩ := hψg.exists_bound_of_continuous
    (Energy.contDiff_gradient hψ₁ (m := 0) (by simp)).continuous
  refine ⟨χ, ?_, fun _ _ => ⟨ψ.nonneg, ψ.le_one⟩, ⟨D, (norm_nonneg _).trans (hD 0), ?_⟩, ?_⟩
  · intro n
    refine ⟨ψ.contDiff.comp (contDiff_id.const_smul _), ?_⟩
    refine (isCompact_closedBall (0 : E) (2 / r n)).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => ?_) isClosed_closedBall)
    have h : ψ (r n • x) ≠ 0 := hx
    have hh : dist (r n • x) (0 : E) < 2 := by
      by_contra hn
      exact h (ψ.zero_of_le_dist (le_of_not_gt hn))
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hr n).le] at hh
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ (hr n), mul_comm]
    exact hh.le
  · intro n x
    rw [semigroupGradient_scale (hψ₁.differentiable (by simp)), norm_smul,
      Real.norm_of_nonneg (hr n).le]
    exact (mul_le_mul (hr₁ n) (hD (r n • x)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro n x hx
    have hb : r n • x ∈ ball (0 : E) ψ.rIn := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hr n).le]
      change ((n : ℝ) + 1)⁻¹ * ‖x‖ < 1
      rwa [← div_eq_inv_mul, div_lt_one₀ (by positivity)]
    exact (ψ.eventuallyEq_one_of_mem_ball hb).comp_tendsto
      (continuous_const_smul (r n)).continuousAt

/-- A compact (C^2) potential has bounded gradient and a global Hessian
lower bound. -/
theorem semigroupCompactPotential_bounds {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (hc : HasCompactSupport Ψ) :
    (∃ B : ℝ, ∀ x, ‖∇ Ψ x‖ ≤ B) ∧
      ∃ K : ℝ, ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ := by
  have hG : HasCompactSupport (∇ Ψ) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (map_zero (toDual ℝ E).symm)
  have hGc := (Energy.contDiff_gradient hΨ (m := 0) (by norm_num)).continuous
  refine ⟨hG.exists_bound_of_continuous hGc, ?_⟩
  have hH : HasCompactSupport (Energy.hess Ψ) := hG.fderiv (𝕜 := ℝ)
  obtain ⟨K, hK⟩ := hH.exists_bound_of_continuous (Energy.continuous_hess hΨ)
  refine ⟨K, fun x u => ?_⟩
  have h₁ := abs_real_inner_le_norm u (Energy.hess Ψ x u)
  have h₂ := ((Energy.hess Ψ x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (hK x) (norm_nonneg u))
  have h := h₁.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg u))
  rw [show ‖u‖ * (K * ‖u‖) = K * ‖u‖ ^ 2 by ring] at h
  linarith only [h, neg_le_abs ⟪u, Energy.hess Ψ x u⟫_ℝ]

end Phi44Eps.Proofs.Reversible.Flow
