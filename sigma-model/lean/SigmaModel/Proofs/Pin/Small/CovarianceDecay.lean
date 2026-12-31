module

public import SigmaModel.Statements.Pin.Auxiliary
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! PinCovarianceDecay, L4504–L4515, in the covariance formulation V12.
-/

public section

open scoped Matrix BigOperators

namespace SigmaModel

theorem PinCovarianceDecay.proof : PinCovarianceDecay.Stmt := by
  intro I _ d D P M a C₁ C₂ ha h1 h2 hP hD htri hrow hM x y
  have hPs : ∀ x y, P x y = P y x := fun x y => by
    have := congrFun (congrFun hP y) x; simpa [Matrix.transpose_apply] using this
  have main : ∀ x y, ∑ z, |P x z| * |M y z| ≤ C₁ * C₂ * Real.exp (-a * D x y) := by
    intro x y
    calc ∑ z, |P x z| * |M y z| ≤
        ∑ z, (Real.exp (a * d x z) * |P x z|) * (C₂ * Real.exp (-a * D x y)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have e1 : Real.exp (-a * D y z) ≤ Real.exp (a * d x z) * Real.exp (-a * D x y) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have := htri x y z; rw [hD z y] at this; nlinarith
          calc |P x z| * |M y z| ≤
                |P x z| * (C₂ * (Real.exp (a * d x z) * Real.exp (-a * D x y))) :=
                mul_le_mul_of_nonneg_left ((hM y z).trans (mul_le_mul_of_nonneg_left e1 h2))
                  (abs_nonneg _)
            _ = _ := by ring
      _ = (∑ z, Real.exp (a * d x z) * |P x z|) * (C₂ * Real.exp (-a * D x y)) := by
          rw [Finset.sum_mul]
      _ ≤ C₁ * (C₂ * Real.exp (-a * D x y)) :=
          mul_le_mul_of_nonneg_right (hrow x) (mul_nonneg h2 (Real.exp_pos _).le)
      _ = _ := by ring
  have a1 : |(P * Mᵀ) x y| ≤ C₁ * C₂ * Real.exp (-a * D x y) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa [abs_mul, Matrix.transpose_apply] using main x y
  have a2 : |(M * P) x y| ≤ C₁ * C₂ * Real.exp (-a * D x y) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := main y x
    rw [hD y x] at this
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun z _ => by rw [abs_mul, hPs z y, mul_comm]
  rw [abs_div, abs_two]
  have := abs_sub ((P * Mᵀ) x y) ((M * P) x y)
  rw [div_le_iff₀ two_pos]
  linarith

end SigmaModel
