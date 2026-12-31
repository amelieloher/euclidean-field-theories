module

public import Phi44.Proofs.P1.Couple.Regression

/-! The first-link initialization and the block-link recursion of
`e.carry`, paper lines 3299–3306. -/

namespace Phi44.Proofs

open Matrix

/-- The first Gaussian regression transports a spin vector by
(64(C^{-1}+64B)^{-1} = D^{-1}BC), where (D=BCB+B/64). -/
public theorem coupling_first_carry_matrix {X : Type*} [Fintype X] [DecidableEq X]
    (C B : Matrix X X ℝ) (hC : C.PosDef) (hB : B.PosDef) :
    let D := B * C * B + (64 : ℝ)⁻¹ • B
    (64 : ℝ) • (C⁻¹ + (64 : ℝ) • B)⁻¹ = D⁻¹ * (B * C) := by
  intro D
  let P := C⁻¹ + (64 : ℝ) • B
  have hP : P.PosDef := hC.inv.add (hB.smul (by norm_num : (0 : ℝ) < 64))
  have hCP := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  have hPP := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have hS : (B * C * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hB.isHermitian.isSymm.eq]
      using hC.posSemidef.mul_mul_conjTranspose_same B
  have hD : D.PosDef := Matrix.PosDef.posSemidef_add hS (hB.smul (by norm_num : (0 : ℝ) < (64 : ℝ)⁻¹))
  have hDP := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  have hprod : (B * C) * P = (64 : ℝ) • D := by
    change (B * C) * (C⁻¹ + (64 : ℝ) • B) =
      (64 : ℝ) • (B * C * B + (64 : ℝ)⁻¹ • B)
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv_cancel_right _ _ hCP, Matrix.mul_smul, smul_add,
      smul_smul, mul_inv_cancel₀ (by norm_num : (64 : ℝ) ≠ 0), one_smul, add_comm]
  have hright : B * C = (64 : ℝ) • (D * P⁻¹) := by
    rw [← Matrix.smul_mul, ← hprod, Matrix.mul_nonsing_inv_cancel_right _ _ hPP]
  change (64 : ℝ) • P⁻¹ = D⁻¹ * (B * C)
  conv_rhs => rw [hright, Matrix.mul_smul, Matrix.nonsing_inv_mul_cancel_left _ _ hDP]

/-- A standard block link extends a precision-weighted carry by its block
map, keeping the spin covariance and all earlier block maps on the right. -/
public theorem coupling_extend_carry_matrix {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
    (C : Matrix X X ℝ) (T : Matrix Y X ℝ) (L : Matrix X Z ℝ) (hC : C.PosDef) :
    let D := T * C * Tᵀ + 1
    let A := (C⁻¹ + Tᵀ * T)⁻¹ * Tᵀ
    Aᵀ * (C⁻¹ * L) = D⁻¹ * (T * L) := by
  intro D A
  ext i j
  have h := congrFun (coupling_standard_carry C T hC (fun x => L x j)) i
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h

end Phi44.Proofs
