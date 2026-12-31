module

public import SigmaModel.Proofs.Del.RefinementEstimates.SecondBounds

/-!
# DelRefinementEstimates: scaling the discrete curvature estimate
The residual term and the sparse strip term of P2:L4450–4459 have different counting
volumes. The latter determines the common bound in physical units.
-/

public section

namespace SigmaModel.DelRefinementEstimates

/-- A positive coefficient dominating all three terms of the scaled curvature estimate. -/
@[expose] noncomputable def curvatureConstant (c P Q τ M S U : ℝ) : ℝ :=
  12/c*((1/(2*c)+1/2)*(2*U^2*(M+1)^2+2*τ^2*P^2*S*U)+324*τ^2*Q)

/-- Scale an area term, a strip term, and a cutoff term with the same power of the mesh. -/
theorem curvature_scale {h c P Q τ M S U V E B : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hc : 0 < c) (hQ : 0 ≤ Q)
    (hM : 0 ≤ M)
    (hV : V ≤ (U/h)^2) (hE : 0 ≤ E) (hE' : E ≤ (M+1)*h^(9/5 : ℝ))
    (hB : B ≤ S*(U/h)) :
    12/c*((1/(2*c)+1/2)*(2*V*E^2+2*(τ*h^(9/10 : ℝ))^2*P^2*B)+
      324*(τ*h^(9/10 : ℝ))^2*Q) ≤
      curvatureConstant c P Q τ M S U*h^(4/5 : ℝ) := by
  have he (x : ℝ) : (h^x)^2 = h^(2*x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
    norm_num [mul_comm]
  have he₁ : (U/h)^2*((M+1)*h^(9/5 : ℝ))^2 =
      U^2*(M+1)^2*h^(8/5 : ℝ) := by
    rw [mul_pow, he]
    have hp : h^(2*(9/5 : ℝ)) = h^2*h^(8/5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hh]
      norm_num
    rw [hp]
    field_simp
  have he₂ : (τ*h^(9/10 : ℝ))^2*P^2*(S*(U/h)) =
      τ^2*P^2*S*U*h^(4/5 : ℝ) := by
    rw [mul_pow, he]
    have hp : h^(2*(9/10 : ℝ)) = h*h^(4/5 : ℝ) := by
      conv_rhs => lhs; rw [← Real.rpow_one h]
      rw [← Real.rpow_add hh]
      norm_num
    rw [hp]
    field_simp
  have h₁ : V*E^2 ≤ U^2*(M+1)^2*h^(4/5 : ℝ) := calc
    _ ≤ (U/h)^2*E^2 := mul_le_mul_of_nonneg_right hV (sq_nonneg _)
    _ ≤ (U/h)^2*((M+1)*h^(9/5 : ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE hE' _) (sq_nonneg _)
    _ ≤ _ := by
      rw [he₁]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hh hh₁ (by norm_num)) (by positivity)
  have h₂ : (τ*h^(9/10 : ℝ))^2*P^2*B ≤ τ^2*P^2*S*U*h^(4/5 : ℝ) :=
    (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq he₂
  have h₃ : (τ*h^(9/10 : ℝ))^2*Q ≤ τ^2*Q*h^(4/5 : ℝ) := by
    rw [mul_pow, he, mul_right_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh hh₁ (by norm_num)) (by positivity)
  unfold curvatureConstant
  rw [← show 12/c*((1/(2*c)+1/2)*(2*(U^2*(M+1)^2*h^(4/5 : ℝ))+
      2*(τ^2*P^2*S*U*h^(4/5 : ℝ)))+324*(τ^2*Q*h^(4/5 : ℝ))) =
      12/c*((1/(2*c)+1/2)*(2*U^2*(M+1)^2+2*τ^2*P^2*S*U)+
        324*τ^2*Q)*h^(4/5 : ℝ) by ring]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left
      (by linarith only [h₁, h₂]) (by positivity))
      (by linarith only [h₃])) (by positivity)

end SigmaModel.DelRefinementEstimates
