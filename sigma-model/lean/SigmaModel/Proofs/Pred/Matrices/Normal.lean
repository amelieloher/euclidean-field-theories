module

public import SigmaModel.Statements.Pred.MatrixFacts
import Mathlib.Tactic.Abel

/-! CutNormalEquations, P2:L1035–1049, L3228.
-/

public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Matrix

namespace SigmaModel

theorem CutNormalEquations.proof : CutNormalEquations.Stmt := by
  intro g φ K hQ hK hKs hq hA Q C P S
  set A := g.A φ K with hAdef
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit
  have hCA : C * A = 1 := Matrix.nonsing_inv_mul _ hdet
  have hAC : A * C = 1 := Matrix.mul_nonsing_inv _ hdet
  have hAe : A = K + Q.transpose * Q := rfl
  have hCt : C.transpose = C := by
    have : A.transpose = A := by
      rw [hAe, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hK]
    change (A⁻¹).transpose = A⁻¹
    rw [Matrix.transpose_nonsing_inv, this]
  have hAP : A * P = Q.transpose := by
    rw [show P = C * Q.transpose from rfl, ← Matrix.mul_assoc, hAC, Matrix.one_mul]
  have hS : S = 1 - Q * P := rfl
  have hKP : K * P = Q.transpose * S := by
    have : K = A - Q.transpose * Q := by rw [hAe]; abel
    rw [this, Matrix.sub_mul, hAP, hS, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hPt : P.transpose = Q * C := by
    rw [show P = C * Q.transpose from rfl, Matrix.transpose_mul, Matrix.transpose_transpose, hCt]
  have hSt : S.transpose = S := by
    rw [hS, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hPt,
      show P = C * Q.transpose from rfl, Matrix.mul_assoc]
  have hSQ : S * Q = Q * C * K := by
    have := congrArg Matrix.transpose hKP
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hK, hPt, hSt,
      Matrix.transpose_transpose] at this
    exact this.symm
  have hone : ∀ x, ∑ Y, P x Y = 1 := by
    have h1 : A *ᵥ (fun _ => (1 : ℝ)) = Q.transpose *ᵥ (fun _ => 1) := by
      rw [hAe, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      have e1 : K *ᵥ (fun _ => (1 : ℝ)) = 0 := by
        funext x; simpa [Matrix.mulVec, dotProduct] using hKs x
      have e2 : Q *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
        funext Y; simpa [Matrix.mulVec, dotProduct] using hQ Y
      rw [e1, e2, zero_add]
    have h2 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
      rw [show P = C * Q.transpose from rfl, ← Matrix.mulVec_mulVec, ← h1, Matrix.mulVec_mulVec,
        hCA, Matrix.one_mulVec]
    intro x
    simpa [Matrix.mulVec, dotProduct] using congrFun h2 x
  have hquad : ∀ (M : Matrix g.X g.X ℝ) v, quadratic M v = v ⬝ᵥ M *ᵥ v := by
    intro M v
    simp [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hSpos : S.PosSemidef := by
    -- S = Pᵀ K P + Sᵀ S
    have hdec : S = P.transpose * K * P + S.transpose * S := by
      rw [Matrix.mul_assoc, hKP, ← Matrix.mul_assoc, hSt, ← Matrix.transpose_mul, hS]
      have : (Q * P).transpose = Q * P := by
        have := hSt; rw [hS, Matrix.transpose_sub, Matrix.transpose_one] at this
        exact sub_right_injective this
      rw [this, ← Matrix.add_mul]
      simp
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · exact hSt
    · have h : v ⬝ᵥ S *ᵥ v = quadratic K (P *ᵥ v) + (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := by
        conv_lhs => rw [hdec]
        rw [Matrix.add_mulVec, dotProduct_add, hquad]
        congr 1
        · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [star_trivial]
      rw [h]
      exact add_nonneg (hq _) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  refine ⟨hA.inv, hSpos, hCA, hAC, hAP, hKP, hSQ, hone, fun Y => ?_⟩
  have e : S *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    have h2 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
      funext x; simpa [Matrix.mulVec, dotProduct] using hone x
    have e2 : Q *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
      funext Y; simpa [Matrix.mulVec, dotProduct] using hQ Y
    rw [hS, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h2, e2, sub_self]
  simpa [Matrix.mulVec, dotProduct] using congrFun e Y

end SigmaModel
