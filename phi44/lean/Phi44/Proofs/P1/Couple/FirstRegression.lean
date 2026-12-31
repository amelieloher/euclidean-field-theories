module

public import Phi44.Proofs.P1.Couple.CarryRecursion

/-! Gaussian regression for the first observation, paper lines 3289–3297. -/

namespace Phi44.Proofs

open Matrix

/-- The first Gaussian regression with smoothing (B) reconstructs the
spin covariance from its residual and the propagated upper covariance. -/
public theorem coupling_first_regression_covariance {X : Type*} [Fintype X] [DecidableEq X]
    (C B : Matrix X X ℝ) (hC : C.PosDef) (hB : B.PosDef) :
    let D := B * C * B + (64 : ℝ)⁻¹ • B
    let P := C⁻¹ + (64 : ℝ) • B
    let S := P⁻¹
    let A := (64 : ℝ) • S
    D.PosDef ∧ P.PosDef ∧ S.PosDef ∧ C = S + A * D * Aᵀ := by
  intro D P S A
  have hBs : Bᵀ = B := hB.isHermitian.isSymm.eq
  have hCs : Cᵀ = C := hC.isHermitian.isSymm.eq
  have hD₀ : (B * C * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hBs] using
      hC.posSemidef.mul_mul_conjTranspose_same B
  have hD : D.PosDef :=
    Matrix.PosDef.posSemidef_add hD₀ (hB.smul (by norm_num : (0 : ℝ) < (64 : ℝ)⁻¹))
  have hP : P.PosDef := hC.inv.add (hB.smul (by norm_num : (0 : ℝ) < 64))
  have hS : S.PosDef := hP.inv
  have hDs : Dᵀ = D := hD.isHermitian.isSymm.eq
  have hSs : Sᵀ = S := hS.isHermitian.isSymm.eq
  have hAs : Aᵀ = A := by dsimp only [A]; rw [Matrix.transpose_smul, hSs]
  have hDA : D * A = B * C := by
    rw [show A = D⁻¹ * (B * C) from coupling_first_carry_matrix C B hC hB,
      Matrix.mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det D).mp hD.isUnit)]
  have hAD : A * D = C * B := by
    have hh := congrArg Matrix.transpose hDA
    simpa only [Matrix.transpose_mul, hAs, hDs, hBs, hCs] using hh
  have hCP : C * P = 1 + (64 : ℝ) • (C * B) := by
    change C * (C⁻¹ + (64 : ℝ) • B) = _
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det C).mp hC.isUnit),
      Matrix.mul_smul]
  refine ⟨hD, hP, hS, ?_⟩
  calc
    C = (C * P) * S :=
      (Matrix.mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det P).mp hP.isUnit)).symm
    _ = _ := by
      rw [hCP, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hAD, hAs,
        show A = (64 : ℝ) • S from rfl, Matrix.mul_smul]

end Phi44.Proofs
