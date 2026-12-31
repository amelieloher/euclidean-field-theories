module

public import SigmaModel.Statements.Pred.MatrixFacts
public import SigmaModel.Proofs.Pred.Matrices.InverseDerivative
import Mathlib.Analysis.Calculus.Deriv.Add

/-! CutSchurDerivative, P2:L2897. -/

public section

namespace SigmaModel

open scoped Matrix.Norms.Operator

noncomputable local instance {X : Type*} [Fintype X] :
    TopologicalSpace (Matrix X X ℝ) :=
  (inferInstance : MetricSpace (Matrix X X ℝ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem schur_derivative {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (K D : Matrix X X ℝ) (Q : Matrix Y X ℝ) (t : ℝ)
    (hK : K.transpose = K) (hD : D.transpose = D)
    (hA : IsUnit (K + t • D + Q.transpose * Q)) (y z : Y) :
    HasDerivAt (fun s => (1 - Q * (K + s • D + Q.transpose * Q)⁻¹ *
      Q.transpose : Matrix Y Y ℝ) y z)
      ((((K + t • D + Q.transpose * Q)⁻¹ * Q.transpose).transpose * D *
        ((K + t • D + Q.transpose * Q)⁻¹ * Q.transpose)) y z) t := by
  let A (s : ℝ) := K + s • D + Q.transpose * Q
  let C := (A t)⁻¹
  let P := C * Q.transpose
  have hA' : HasDerivAt A D t := by
    simpa [A] using (((hasDerivAt_id t).smul_const D).const_add K).add_const
      (Q.transpose * Q)
  have hi := PredMatrices.hasDerivAt_matrix_inv hA' hA
  let E := -(C * D * C)
  have hd (i j : X) : HasDerivAt (fun s => (A s)⁻¹ i j) (E i j) t := by
    let entry : Matrix X X ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M => M i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } 1 (fun M => by
        change ‖M i j‖ ≤ 1 * ‖M‖
        simpa only [one_mul] using Bg.ChartEstimates.normEntryLeMatrix M i j)
    have hentry (M : Matrix X X ℝ) : entry M = M i j := rfl
    have h := entry.hasFDerivAt.comp_hasDerivAt t hi
    simpa only [Function.comp_def, E, C, hentry] using h
  have hleft (i : Y) (j : X) :
      HasDerivAt (fun s => (Q * (A s)⁻¹) i j) ((Q * E) i j) t := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (hd k j).const_mul (Q i k)
  have hright : HasDerivAt (fun s => (Q * (A s)⁻¹ * Q.transpose) y z)
      ((Q * E * Q.transpose) y z) t := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (hleft y k).mul_const (Q.transpose k z)
  have hCt : C.transpose = C := by
    have hAt : (A t).transpose = A t := by
      simp [A, Matrix.transpose_add, Matrix.transpose_mul, hK, hD]
    dsimp [C]
    rw [Matrix.transpose_nonsing_inv, hAt]
  have hE : -(Q * E * Q.transpose) = P.transpose * D * P := by
    simp [E, P, Matrix.transpose_mul, hCt, Matrix.mul_assoc]
  have h := (hasDerivAt_const t ((1 : Matrix Y Y ℝ) y z)).sub hright
  simp only [zero_sub] at h
  change HasDerivAt (fun s => (1 - Q * (A s)⁻¹ * Q.transpose : Matrix Y Y ℝ) y z)
    ((P.transpose * D * P) y z) t
  rw [← hE]
  exact h

theorem CutSchurDerivative.proof : CutSchurDerivative.Stmt := by
  intro X Y _ _ _ _ K D Q t hK hD A hA P y z
  exact schur_derivative K D Q t hK hD hA y z

end SigmaModel
