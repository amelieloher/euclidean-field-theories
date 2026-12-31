module

public import Phi44.Proofs.S7b.Shift.StepPotential
public import Phi44.Statements.S7b.MixtureCoercivity
import Phi44.Proofs.S7.Convex.Laplacian
import Phi44.Proofs.S7b.Gibbs.Moments

/-! Regularity and coercivity of a conditional potential at one link. -/

public section

open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

private theorem shift_conditional_smooth {V : TorusField (b * n) → ℝ} (hV : ContDiff ℝ ∞ V)
    (p : TorusField n) : ContDiff ℝ ∞ (conditionalPotential b V p) := by
  unfold conditionalPotential Matrix.mulVec dotProduct
  fun_prop

private theorem shift_const_higher {X : Type*} [Fintype X] [DecidableEq X] {G : (X → ℝ) → ℝ}
    (hG : ContDiff ℝ 2 G) (h : ∀ φ i j,
      sitePartial i (sitePartial j G) φ = sitePartial i (sitePartial j G) 0) :
    ∀ k ≥ 2, iteratedFDeriv ℝ k G = fun _ => iteratedFDeriv ℝ k G 0 := by
  classical
  have two : iteratedFDeriv ℝ 2 G = fun _ => iteratedFDeriv ℝ 2 G 0 := by
    funext φ
    ext x
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    have he (z : X → ℝ) : (∑ i, z i • (Pi.single i 1 : X → ℝ)) = z := by
      exact pi_eq_sum_univ' z |>.symm
    calc
      _ = ∑ i, ∑ j, (x 0 i * x 1 j) * sitePartial i (sitePartial j G) φ := by
        nth_rw 1 [← he (x 0)]
        nth_rw 1 [← he (x 1)]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
          gibbs_secondPartial hG]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, (x 0 i * x 1 j) * sitePartial i (sitePartial j G) 0 := by simp only [h]
      _ = _ := by
        symm
        nth_rw 1 [← he (x 0)]
        nth_rw 1 [← he (x 1)]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
          gibbs_secondPartial hG]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have aux (k : ℕ) (hk : iteratedFDeriv ℝ k G = fun _ => iteratedFDeriv ℝ k G 0) :
      iteratedFDeriv ℝ (k + 1) G = fun _ => 0 := by
    rw [iteratedFDeriv_succ_eq_comp_left, hk, fderiv_fun_const]
    funext φ
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => X → ℝ) ℝ).symm.toLinearEquiv.map_zero
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact two
  | succ k hk ih =>
    have hz := aux k ih
    rw [hz]

/-- Adding the quadratic from the block law preserves the uniform bounds
on derivatives of order two and higher. -/
theorem shift_conditional_bounded {V : TorusField (b * n) → ℝ}
    (hV : HasBoundedHigherDerivs V) (p : TorusField n) :
    HasBoundedHigherDerivs (conditionalPotential b V p) := by
  let G := conditionalPotential b (fun _ => 0) p
  have hG := shift_conditional_smooth (b := b) (V := fun _ => 0) contDiff_const p
  have hG' (φ i j) : sitePartial i (sitePartial j G) φ =
      sitePartial i (sitePartial j G) 0 := by
    change sitePartial i (sitePartial j (conditionalPotential b (fun _ => 0) p)) φ =
      sitePartial i (sitePartial j (conditionalPotential b (fun _ => 0) p)) 0
    rw [shift_conditional_secondPartial contDiff_const, shift_conditional_secondPartial contDiff_const]
    have hz : (sitePartial j (fun _ : TorusField (b * n) => 0)) = fun _ => 0 := by
      funext φ
      simp only [sitePartial, fderiv_fun_const, Pi.zero_apply, zero_apply]
    simp only [hz, sitePartial, fderiv_fun_const, Pi.zero_apply, zero_apply]
  refine ⟨shift_conditional_smooth hV.contDiff p, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hV.bounded k hk
  let D := ‖iteratedFDeriv ℝ k G 0‖
  refine ⟨C + D, fun φ => ?_⟩
  have he : conditionalPotential b V p = V + G := by
    funext ψ
    simp only [G, conditionalPotential, zero_add, Pi.add_apply]
  have hGk := shift_const_higher (hG.of_le (by simp)) hG' k hk
  rw [he, iteratedFDeriv_add (hV.contDiff.of_le (by simp)) (hG.of_le (by simp)), hGk]
  exact (norm_add_le _ _).trans (add_le_add_left (hC φ) _)

/-- The mixture coercivity bound at multiplier one gives the uniform
positive Hessian bound needed for the mode and the classical inverse. -/
theorem shift_conditional_hessianGE {V : TorusField (b * n) → ℝ} (hV : ContDiff ℝ 2 V)
    {c : ℝ} (hc : 0 < c) (p : TorusField n)
    (h : ∀ φ f : TorusField (b * n),
      c * (f ⬝ᵥ ((-laplacian (b * n) +
        ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)) *ᵥ f)) ≤
      f ⬝ᵥ ((hessian V φ + (blockAvg b n)ᵀ * blockAvg b n) *ᵥ f)) :
    HessianGE (c * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b V p) := by
  intro φ f
  have hh := h φ f
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, convex_laplacian_energy] at hh
  have hl : 0 ≤ ∑ k : Fin 4, ∑ x, (f (x + unitSite k) - f x) ^ 2 := by positivity
  have hdiag : f ⬝ᵥ f = ∑ x, f x ^ 2 := by simp only [dotProduct, pow_two]
  rw [hdiag] at hh
  have he (i j : TorusSite (b * n)) :
      sitePartial i (sitePartial j V) φ = hessian V φ i j := by
    rw [gibbs_secondPartial hV, hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply]
    rfl
  simp only [shift_conditional_secondPartial hV, he]
  rw [show (∑ x, ∑ x', f x * (hessian V φ x x' + ((blockAvg b n)ᵀ * blockAvg b n) x x') * f x') =
      f ⬝ᵥ ((hessian V φ + (blockAvg b n)ᵀ * blockAvg b n) *ᵥ f) by
    simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring]
  nlinarith only [hh, mul_nonneg hc.le hl]

end Phi44.Proofs
