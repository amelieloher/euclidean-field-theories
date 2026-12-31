module

public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7b.Ord5.Polynomials
import Phi44.Proofs.S7b.Adm.Calculus
import Mathlib.Tactic.Ring

/-!
# Quadratic interpolation and its conditional law

The quadratic form of line 1453 yields the inverse and the conditional
mean at line 1460 after adding the block penalty and completing the square.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}

/-- The second Taylor term is half the quadratic form of the Hessian. -/
public theorem ordFive_taylor_quadratic (z : TorusField N) :
    ordFiveTaylorTerm H 2 z = 1 / 2 * (z ⬝ᵥ (hessian H 0 *ᵥ z)) := by
  rw [ordFiveTaylorTerm, adm_hessian_form]
  norm_num

variable {b : ℕ} [NeZero b]

/-- Additive constants cancel when normalizing a Gibbs law. -/
public theorem ordFive_gibbs_add_const (W : TorusField N → ℝ) (a : ℝ) :
    gibbsLaw (fun z => W z + a) = gibbsLaw W := by
  unfold gibbsLaw Measure.tilted
  congr 1
  funext z
  simp only [neg_add, Real.exp_add]
  rw [show (∫ x, Real.exp (-W x) * Real.exp (-a)) =
      (∫ x, Real.exp (-W x)) * Real.exp (-a) from integral_mul_const _ _,
    mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- The matrix of the conditional quadratic is the Hessian interpolated
between zero and the mode plus the block Gram matrix. -/
public theorem ordFive_quadratic_form (A B : Matrix (TorusSite N) (TorusSite N) ℝ)
    (u : ℝ) (z : TorusField N) :
    (1 - u) * (1 / 2 * (z ⬝ᵥ (A *ᵥ z))) + u * (1 / 2 * (z ⬝ᵥ (B *ᵥ z))) =
      1 / 2 * (z ⬝ᵥ ((A + u • (B - A)) *ᵥ z)) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_sub, smul_eq_mul]
  ring

/-- Gaussian law at each point of the quadratic path. -/
public theorem ordFive_quadratic_law (hquad : GibbsLaw.quadratic.Stmt)
    (A : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (hA : (A + (blockAvg b N)ᵀ * blockAvg b N).PosDef) (p : TorusField N) :
    let T := blockAvg b N
    let B := A + Tᵀ * T
    conditionalLaw b (fun z => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) p =
      (multivariateGaussian (WithLp.toLp 2 ((B⁻¹ * Tᵀ) *ᵥ p)) B⁻¹).map WithLp.ofLp := by
  let T := blockAvg b N
  let B := A + Tᵀ * T
  have he (z : TorusField (b * N)) :
      conditionalPotential b (fun z => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) p z =
      (1 / 2 * (z ⬝ᵥ (B *ᵥ z)) - (Tᵀ *ᵥ p) ⬝ᵥ z) + 1 / 2 * (p ⬝ᵥ p) := by
    change 1 / 2 * (z ⬝ᵥ (A *ᵥ z)) + 1 / 2 * ∑ y, ((T *ᵥ z) y - p y) ^ 2 = _
    rw [show B = A + Tᵀ * T from rfl, Matrix.add_mulVec, dotProduct_add,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
      dotProduct_comm (Tᵀ *ᵥ p) z, Matrix.dotProduct_transpose_mulVec]
    have hs : (∑ y, ((T *ᵥ z) y - p y) ^ 2) =
        (T *ᵥ z) ⬝ᵥ (T *ᵥ z) - 2 * (p ⬝ᵥ (T *ᵥ z)) + p ⬝ᵥ p := by
      simp only [dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [hs]
    ring
  change gibbsLaw (conditionalPotential b (fun z => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) p) = _
  rw [funext he, ordFive_gibbs_add_const, ← Matrix.mulVec_mulVec]
  exact (hquad _ B (Tᵀ *ᵥ p) hA).2

end Phi44.Proofs
