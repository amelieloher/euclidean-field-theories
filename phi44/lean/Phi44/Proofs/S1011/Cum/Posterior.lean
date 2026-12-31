module

public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Defs.S7b.ConditionalLaw
import Mathlib.Tactic.Ring

/-!
# Gaussian posterior for the reference step

Completing the square in the conditional potential of paper line 608,
as used in Lemma 11.7, line 3712.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators

namespace Phi44.Proofs.Cum

private theorem gibbs_add_const {X : Type*} [Fintype X] (H : (X → ℝ) → ℝ) (c : ℝ) :
    gibbsLaw (fun x => H x + c) = gibbsLaw H := by
  unfold gibbsLaw Measure.tilted
  congr 1
  funext x
  simp_rw [neg_add, Real.exp_add, integral_mul_const,
    mul_div_mul_right _ _ (Real.exp_pos (-c)).ne']

private theorem square_noise {X Y : Type*} [Fintype X] [Fintype Y]
    (T : Matrix Y X ℝ) (x : X → ℝ) (z : Y → ℝ) :
    (∑ y, ((T *ᵥ x) y - z y) ^ 2) =
      (x ⬝ᵥ ((Tᵀ * T) *ᵥ x)) - 2 * ((Tᵀ *ᵥ z) ⬝ᵥ x) + (z ⬝ᵥ z) := by
  have hcross : (Tᵀ *ᵥ z) ⬝ᵥ x = z ⬝ᵥ (T *ᵥ x) := by
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
  rw [hcross, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The conditional law for the reference energy has mean `J_m z` and
covariance `Γ_m`. -/
theorem conditionalLaw_reference (hquad : GibbsLaw.quadratic.Stmt)
    (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t : ℝ)
    (hC : (refCov b m (b * N) ν t).PosDef) (z : TorusField N) :
    conditionalLaw b (fun x => 1 / 2 * (x ⬝ᵥ ((refCov b m (b * N) ν t)⁻¹ *ᵥ x))) z =
      (multivariateGaussian (WithLp.toLp 2 (refJ b m N ν t *ᵥ z))
        (refGamma b m N ν t)).map WithLp.ofLp := by
  let T := blockAvg b N
  let C := refCov b m (b * N) ν t
  let A := C⁻¹ + Tᵀ * T
  have hA : A.PosDef := hC.inv.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self T)
  have he (x : TorusField (b * N)) :
      conditionalPotential b (fun u => 1 / 2 * (u ⬝ᵥ (C⁻¹ *ᵥ u))) z x =
        (1 / 2 * (x ⬝ᵥ (A *ᵥ x)) - (Tᵀ *ᵥ z) ⬝ᵥ x) + 1 / 2 * (z ⬝ᵥ z) := by
    change 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x)) + 1 / 2 *
        (∑ y, ((T *ᵥ x) y - z y) ^ 2) = _
    rw [square_noise]
    simp only [A, Matrix.add_mulVec, dotProduct_add]
    ring
  change gibbsLaw (conditionalPotential b (fun u => 1 / 2 * (u ⬝ᵥ (C⁻¹ *ᵥ u))) z) = _
  rw [funext he, gibbs_add_const, (hquad (TorusSite (b * N)) A (Tᵀ *ᵥ z) hA).2]
  simp only [refJ, refGamma, ← Matrix.mulVec_mulVec, A, T, C]

end Phi44.Proofs.Cum
