module

public import SigmaModel.Proofs.Drift.OneStep.WeightedMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing

/-!
# Resolvent and insertion differences

L2348 and L2418. The change in the covariance contributes a
precision difference through the resolvent identity. The first
and second differentiated inverse kernels are products of
three and five localized matrix factors.
-/

public section

namespace SigmaModel.DriftMapOneStepBounds

open Bg

section

variable {X : Type} [Fintype X] [DecidableEq X]
variable {r : X → X → ℝ} {a : ℝ}

theorem matrix_resolvent_change (ha : 0 ≤ a) (hr : ∀ x y, 0 ≤ r x y)
    (ht : ∀ x y z, r x z ≤ r x y + r y z)
    (K K' : Matrix X X ℝ) (hK : IsUnit K) (hK' : IsUnit K')
    {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hC : KernelBound r a (K⁻¹ : Matrix X X ℝ) M M)
    (hC' : KernelBound r a (K'⁻¹ : Matrix X X ℝ) M M)
    (hΔ : KernelBound r a (K'-K) E E) :
    KernelBound r a (K'⁻¹ - K⁻¹) (M*E*M) (M*E*M) := by
  have he : K'⁻¹ - K⁻¹ = -(K'⁻¹ * (K'-K) * K⁻¹) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, neg_sub,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det K').mp hK'), one_mul,
      Matrix.mul_assoc K'⁻¹ K K⁻¹,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det K).mp hK),
      Matrix.mul_one]
  rw [he]
  exact matrix_bound_neg (matrix_bound_mul ha hr ht (mul_nonneg hM hE) hM
    (matrix_bound_mul ha hr ht hM hE hC' hΔ) hC)

omit [DecidableEq X] in
/-- Two insertions have a uniform difference bound, charging the changes
of the inverse and the two copies of the first scalar direction. -/
theorem matrix_second_insertion_change (ha : 0 ≤ a) (hr : ∀ x y, 0 ≤ r x y)
    (ht : ∀ x y z, r x z ≤ r x y + r y z)
    {C C' V V' : Matrix X X ℝ} {M B E D : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hC : KernelBound r a C M M) (hC' : KernelBound r a C' M M)
    (hV : KernelBound r a V B B) (hV' : KernelBound r a V' B B)
    (hΔ : KernelBound r a (C'-C) E E) (hVΔ : KernelBound r a (V'-V) D D) :
    KernelBound r a (C'*V'*C'*V'*C' - C*V*C*V*C)
      (3*M^2*B^2*E + 2*M^3*B*D) (3*M^2*B^2*E + 2*M^3*B*D) := by
  have hCV := matrix_bound_mul ha hr ht hM hB hC hV
  have hCV' := matrix_bound_mul ha hr ht hM hB hC' hV'
  have hCVdiff := matrix_product_change ha hr ht hM hB hE hD hC' hV hΔ hVΔ
  have hCVC := matrix_bound_mul ha hr ht (mul_nonneg hM hB) hM hCV hC
  have hCVC' := matrix_bound_mul ha hr ht (mul_nonneg hM hB) hM hCV' hC'
  have hCVCdiff := matrix_product_change ha hr ht (mul_nonneg hM hB) hM
    (by positivity) hE hCV' hC hCVdiff hΔ
  have h := matrix_product_change ha hr ht (by positivity : 0 ≤ M*B*M)
    (mul_nonneg hB hM) (by positivity) (by positivity) hCVC'
    (matrix_bound_mul ha hr ht hB hM hV hC) hCVCdiff
    (matrix_product_change ha hr ht hB hM hD hE hV' hC hVΔ hΔ)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
  convert h using 1 <;> ring

end

end SigmaModel.DriftMapOneStepBounds
