module

public import Phi44.Proofs.S9.Infrared.ReflectionGeometry
import Mathlib.Tactic.Ring

/-! Summation by parts and the shifted Dirichlet form for the Laplacian in e.infrared. -/

public section

open scoped Matrix

namespace Phi44.Proofs.Infrared

variable {N : ℕ} [NeZero N]

private theorem gradient_pairing (φ w : TorusField N) :
    (∑ b : Bond N, Bond.gradient φ b * Bond.gradient w b) =
      ((-laplacian N) *ᵥ w) ⬝ᵥ φ := by
  classical
  have shift (k : Fin 4) (f : TorusSite N → ℝ) :
      ∑ x, f (x + unitSite k) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (unitSite k)) f
  simp only [Fintype.sum_prod_type, Bond.gradient, Matrix.neg_mulVec, Pi.neg_apply,
    laplacian_mulVec_apply, dotProduct, ← Finset.sum_neg_distrib, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have h₁ := shift k (fun x => φ x * w x)
  have h₂ := shift k (fun x => φ x * w (x - unitSite k))
  simp only [add_sub_cancel_right] at h₂
  simp only [sub_mul, mul_sub, add_mul, neg_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [h₁, h₂]
  simp only [mul_comm (φ _) (w _), mul_assoc, ← Finset.mul_sum]
  ring

/-- Adding the Green gradient to the exponent produces the linear source and its quadratic cost. -/
theorem shifted_gradient_exponent (φ v w : TorusField N)
    (hw : (-laplacian N) *ᵥ w = v) (t : ℝ) :
    -(1 / 2 : ℝ) * (∑ b : Bond N, (Bond.gradient φ b - t * Bond.gradient w b)^2) =
      -(1 / 2 : ℝ) * (∑ b : Bond N, Bond.gradient φ b ^ 2) +
        t * (v ⬝ᵥ φ) - t^2 / 2 * (v ⬝ᵥ w) := by
  have hcross := gradient_pairing φ w
  have hdiag := gradient_pairing w w
  rw [hw] at hcross hdiag
  have he :
      (∑ b : Bond N, (Bond.gradient φ b - t * Bond.gradient w b)^2) =
        (∑ b : Bond N, Bond.gradient φ b ^ 2) -
          (2 * t) * (∑ b : Bond N, Bond.gradient φ b * Bond.gradient w b) +
          t^2 * (∑ b : Bond N, Bond.gradient w b ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [he, hcross, pow_two t]
  simp_rw [pow_two, hdiag]
  ring

end Phi44.Proofs.Infrared
