module

public import SigmaModel.Defs.Spin.Auxiliary
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The Gaussian score variance for SpinOutputRegular

Paper 1, L3297–L3302 and L5213–L5216. The observation part of the precision
bounds the variance of a score in any output direction.
-/

public section

open Matrix
open scoped Matrix Kronecker

namespace SigmaModel.SpinOutput

private theorem cov_gram_inverse {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] {O : StepOps X Y} {u : Fin 2 → X}
    {v : Fin 2 → Y} {c₀ : ℝ} (hO : O.IsExact u v c₀) :
    let P : Matrix X X ℝ := O.cov
    let H : Matrix X X ℝ := O.gram u c₀
    P * H = 1 := by
  intro P H
  ext x y
  have he := congrFun (congrFun hO.cov_left x) y
  change (∑' z, O.cov x z * O.gram u c₀ z y) = kerOne x y at he
  rw [tsum_fintype] at he
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hxy : x = y <;>
    simpa only [P, H, kerOne, hxy, ite_true, ite_false] using he

private theorem gram_decomposition {X Y : Type} [Fintype X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] (O : StepOps X Y) (u : Fin 2 → X) (c₀ : ℝ) :
    let R : Matrix (RowOf X) X ℝ := rowKer u c₀ O.root
    let Q : Matrix Y X ℝ := O.avg
    (O.gram u c₀ : Matrix X X ℝ) = Rᴴ * R + Qᴴ * Q := by
  intro R Q
  ext x z
  simp only [R, Q, StepOps.gram, kerMul, kerT, tsum_fintype, Matrix.add_apply]
  rfl

/-- Positive definiteness of the covariance of an exact finite step. -/
theorem covariance_posDef {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] {O : StepOps X Y} {u : Fin 2 → X}
    {v : Fin 2 → Y} {c₀ : ℝ} (hO : O.IsExact u v c₀) :
    Matrix.PosDef (O.cov : Matrix X X ℝ) := by
  have hinv := cov_gram_inverse hO
  let H : Matrix X X ℝ := O.gram u c₀
  have hH : H.PosSemidef := by
    rw [show H = _ from gram_decomposition O u c₀]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).add
      (Matrix.posSemidef_conjTranspose_mul_self _)
  have hpos := hH.posDef_iff_isUnit.mpr (IsUnit.of_mul_eq_one_right _ hinv)
  rw [← Matrix.inv_eq_left_inv hinv]
  exact hpos.inv

private theorem coord_kronecker {X : Type} (n : ℕ) (C : Matrix X X ℝ) :
    spinCovCoords n C = C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  by_cases hij : i = j <;> simp [spinCovCoords, hij]

/-- Ambient coordinate copies of a positive definite site covariance are positive definite. -/
theorem covariance_coords_posDef {X : Type} [Fintype X] [DecidableEq X]
    {P : Matrix X X ℝ} (hP : P.PosDef) (n : ℕ) :
    (spinCovCoords n P).PosDef := by
  rw [coord_kronecker]
  exact hP.kronecker Matrix.PosDef.one

/-- Averaging transposed in ambient coordinates, the linear source of the Gaussian. -/
def sourceMatrix {X Y : Type*} (n : ℕ) (Q : Y → X → ℝ) :
    Matrix (X × Fin n) (Y × Fin n) ℝ :=
  (Matrix.of Q)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

theorem sourceMatrix_mulVec {X Y : Type*} [Fintype Y] (n : ℕ)
    (Q : Y → X → ℝ) (w : Y × Fin n → ℝ) (x : X) (i : Fin n) :
    (sourceMatrix n Q *ᵥ w) (x, i) = ∑ y, Q y x * w (y, i) := by
  simp [mulVec, dotProduct, sourceMatrix, Fintype.sum_prod_type, Matrix.one_apply]

/-- The mean in the chart is covariance times the observation source. -/
theorem auxiliary_mean_eq {L r n : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n)
    (hD : D.ops.IsExact ((spinAux L r).per 0).step ((spinAux L r).per 1).step D.c₀)
    (V : Config ((spinAux L r).Grp 1) n) :
    D.mean V = spinCovCoords n D.ops.cov *ᵥ
      (sourceMatrix n D.ops.avg *ᵥ (fun y => D.coords V y.1 y.2)) := by
  have hP := hD.pred_eq
  funext ⟨x, j⟩
  rw [SpinAuxiliary.mean]
  let T := spinAux L r
  let p := sourceMatrix n D.ops.avg *ᵥ (fun y => D.coords V y.1 y.2)
  have hrow : (spinCovCoords n D.ops.cov *ᵥ p) (x, j) =
      ∑ z : T.Grp 0, D.ops.cov x z * p (z, j) := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    simp only [spinCovCoords, ite_mul, zero_mul]
    simp
  rw [hrow]
  have hp (z : T.Grp 0) : p (z, j) = ∑ y : T.Grp 1, D.ops.avg y z * D.coords V y j :=
    sourceMatrix_mulVec n D.ops.avg (fun y => D.coords V y.1 y.2) z j
  simp_rw [hp, hP, kerMul, kerT, tsum_fintype, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

end SigmaModel.SpinOutput
