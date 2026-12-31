module

public import SigmaModel.Proofs.Drift.MapRegularity.Inverse
public import SigmaModel.Proofs.Drift.OneStep.SchurDirectionLimits
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The finite Schur insertion formulas

L2387 and L2406. The time-one derivative is the average of one
precision insertion, and the time-two curvature is twice the
negative average of two precision insertions.
-/

public section

open scoped Matrix Matrix.Norms.Operator

namespace SigmaModel.DriftMapOneStepBounds

/-- Averaging a fine matrix at both ends is linear in the matrix. -/
@[expose] noncomputable def averageEntryMap {X Y : Type} [Fintype X] [Fintype Y]
    (Q : Matrix Y X ℝ) (x y : Y) : Matrix X X ℝ →L[ℝ] ℝ :=
  ({
    toFun := fun C => (Q*C*Qᵀ) x y
    map_add' := fun C D => by simp [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    map_smul' := fun c C => by simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
  } : Matrix X X ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

theorem averageEntryMap_apply {X Y : Type} [Fintype X] [Fintype Y]
    (Q : Matrix Y X ℝ) (x y : Y) (C : Matrix X X ℝ) :
    averageEntryMap Q x y C = (Q*C*Qᵀ) x y := rfl

theorem scalar_line_insertions {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (Q : Matrix Y X ℝ) (K B : Matrix X X ℝ)
    (hK : IsUnit (K+Qᵀ*Q)) (x y : Y) :
    let C := (K+Qᵀ*Q)⁻¹
    let S (t : ℝ) := (1 - Q * (K+Qᵀ*Q+t • B)⁻¹ * Qᵀ : Matrix Y Y ℝ) x y
    deriv S 0 = (Q*(C*B*C)*Qᵀ) x y ∧
      iteratedDeriv 2 S 0 = -2 * (Q*(C*B*C*B*C)*Qᵀ) x y := by
  intro C S
  let A := K+Qᵀ*Q
  let ev := averageEntryMap Q x y
  have hA : IsUnit (A + (0 : ℝ) • B) := by simpa [A] using hK
  have h (j : ℕ) := DriftMapRegularity.iteratedDeriv_inverse_line ev A B 0 hA j
  have h₀ (j : ℕ) : iteratedDeriv j (fun t : ℝ => ev ((A+t • B)⁻¹)) 0 =
      (j.factorial : ℝ) * ((-1 : ℝ)^j * ev ((C*B)^j*C)) := by
    have hj := h j
    simp only [zero_smul, add_zero, ← Matrix.nonsing_inv_eq_ringInverse, smul_eq_mul, A] at hj
    exact hj
  have hs : ContDiffAt ℝ 2 (fun t : ℝ => ev ((A+t • B)⁻¹)) 0 :=
    DriftMapRegularity.inverse_line_smooth ev A B hA 2
  have he : S = fun t => (1 : Matrix Y Y ℝ) x y - ev ((A+t • B)⁻¹) := by
    funext t
    rfl
  constructor
  · rw [he, deriv_fun_sub (differentiableAt_const _) (hs.differentiableAt (by decide)),
      deriv_const, zero_sub, ← iteratedDeriv_one, h₀ 1]
    simp [averageEntryMap_apply, ev]
  · rw [he, iteratedDeriv_fun_sub contDiffAt_const hs, iteratedDeriv_const]
    rw [h₀ 2]
    norm_num [averageEntryMap_apply, ev, pow_two]
    simp only [Matrix.mul_assoc]

end SigmaModel.DriftMapOneStepBounds
