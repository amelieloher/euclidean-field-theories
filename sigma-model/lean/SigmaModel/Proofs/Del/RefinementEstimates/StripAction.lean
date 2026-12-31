module

public import SigmaModel.Statements.Del.RefinementPieces
public import SigmaModel.Proofs.Compact.Margins.Distance
public import SigmaModel.Proofs.Stiff.GridStrip.Schur

/-!
# DelRefinementEstimates: remove the strip discrepancy from the residual
Subtract the constant spin in each row and use the strip sparsity estimate, P2:L4446–4449.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact SigmaModel.Pred
open scoped Matrix

private theorem distance_moment {R : ℕ} [NeZero R] {a : ℝ} (ha : 0 < a) (x : Site R R) :
    ∑ y, (siteDist x y : ℝ)*Real.exp (-a*siteDist x y) ≤
      CompactMargins.expMass a+GridStrip.moment a := by
  calc
    _ ≤ ∑ y : Site R R, (1+(siteDist x y : ℝ)^2)*Real.exp (-a*siteDist x y) := by
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      nlinarith only [sq_nonneg ((siteDist x y : ℝ)-1/2)]
    _ ≤ _ := by
      simp only [add_mul, one_mul, Finset.sum_add_distrib]
      exact add_le_add (CompactMargins.site_exp_sum ha x) (GridStrip.sum_sq_exp_dist ha x)

private theorem squared_strip_row {R : ℕ} [NeZero R] {a d : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (M : Matrix (Site R R) (Site R R) ℝ)
    (hM : ∀ x, ∑ y, M x y = 0) (f : Site R R → ℝ)
    (hf : ∀ x y, |f y-f x| ≤ d*siteDist x y) (x : Site R R) :
    ((M *ᵥ f) x)^2 ≤ d^2*(CompactMargins.expMass a+GridStrip.moment a)^2 *
      (⨆ y, Real.exp (2*a*siteDist x y)*|M x y|^2) := by
  let S := ⨆ y, Real.exp (2*a*siteDist x y)*|M x y|^2
  have hS : 0 ≤ S := (by positivity : 0 ≤ Real.exp (2*a*siteDist x x)*|M x x|^2).trans
    (le_ciSup (Finite.bddAbove_range
      (fun y => Real.exp (2*a*siteDist x y)*|M x y|^2)) x)
  have he (y : Site R R) : |M x y| ≤ Real.sqrt S * Real.exp (-a*siteDist x y) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hS, ← Real.exp_nat_mul]
    have hs : Real.exp (2*a*siteDist x y)*|M x y|^2 ≤ S :=
      le_ciSup (Finite.bddAbove_range (fun y => Real.exp (2*a*siteDist x y)*|M x y|^2)) y
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(-a*siteDist x y) = -(2*a*siteDist x y) by ring,
      Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hs
  have heq : (M *ᵥ f) x = ∑ y, M x y*(f y-f x) := by
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hM, zero_mul, sub_zero]
  have hf' : |(M *ᵥ f) x| ≤ Real.sqrt S*d*(CompactMargins.expMass a+GridStrip.moment a) := by
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ y : Site R R, (Real.sqrt S*d)*((siteDist x y : ℝ)*Real.exp (-a*siteDist x y)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul]
        exact (mul_le_mul (he y) (hf x y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (distance_moment ha x) (by positivity)
  have habs := pow_le_pow_left₀ (abs_nonneg _) hf' 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hS] at habs
  exact habs.trans_eq (by ring)

/-- The squared counting norm of the reference residual on a square is controlled by
the actual residual and the sparse strip defect. -/
theorem strip_residual_bound {R : ℕ} [NeZero R] {a d E S : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d)
    (K J : Matrix (Site R R) (Site R R) ℝ) (hK : ∀ x, ∑ y, K x y = 0)
    (hJ : ∀ x, ∑ y, J x y = 0)
    (f : Site R R → ℝ) (hf : ∀ x y, |f y-f x| ≤ d*siteDist x y)
    (o : Site R R) (l : ℕ)
    (hR : ∀ x ∈ ball o l, |(K *ᵥ f) x| ≤ E)
    (hS : ∑ x ∈ ball o l, (⨆ y, Real.exp (2*a*siteDist x y)*|K x y-J x y|^2) ≤ S) :
    ∑ x ∈ ball o l, ((J *ᵥ f) x)^2 ≤
      2*(ball o l).card*E^2+2*d^2*(CompactMargins.expMass a+GridStrip.moment a)^2*S := by
  let M := K-J
  have hM (x : Site R R) : ∑ y, M x y = 0 := by
    simp only [M, Matrix.sub_apply, Finset.sum_sub_distrib, hK, hJ, sub_zero]
  let D := d^2*(CompactMargins.expMass a+GridStrip.moment a)^2
  have hrow (x : Site R R) (hx : x ∈ ball o l) :
      ((J *ᵥ f) x)^2 ≤ 2*E^2+2*D*(⨆ y, Real.exp (2*a*siteDist x y)*|K x y-J x y|^2) := by
    have hd' := squared_strip_row ha hd M hM f hf x
    have he' := pow_le_pow_left₀ (abs_nonneg _) (hR x hx) 2
    rw [sq_abs] at he'
    have heq : (J *ᵥ f) x = (K *ᵥ f) x-(M *ᵥ f) x := by
      simp [M, Matrix.sub_mulVec]
    rw [heq]
    change ((M *ᵥ f) x)^2 ≤ D*(⨆ y, Real.exp (2*a*siteDist x y)*|K x y-J x y|^2) at hd'
    nlinarith only [hd', he', sq_nonneg ((K *ᵥ f) x+(M *ᵥ f) x)]
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left hS (show 0 ≤ 2*D by dsimp [D]; positivity)
  dsimp only [D] at hh ⊢
  linarith only [hh]

end SigmaModel.DelRefinementEstimates
