module

public import SigmaModel.Proofs.Obs.Trace.Folding
import SigmaModel.Proofs.Obs.Fold.Periodisation

/-! Finite normal equations for centering the covariance square (L899-L905). -/

public section

open scoped Matrix

namespace SigmaModel.ObsTrace
open ObsTorus ObsFold PeriodQuotient

namespace TraceTower

variable (D : TraceTower) (X : TorusChain)

@[expose] noncomputable def foldedK (i : ℕ) : Matrix (X.Grp i) (X.Grp i) ℝ :=
  foldKernel (X.per i).lift (X.per i).proj (convKer (D.κ i))

@[expose] noncomputable def foldedAvg (i : ℕ) : Matrix (X.Grp (i + 1)) (X.Grp i) ℝ :=
  foldKernel (X.per (i + 1)).lift (X.per i).proj (D.grid i).avg

theorem foldedPred_mass (i : ℕ) (x : X.Grp i) :
    ∑ y, D.foldedPred X i x y = 1 := by
  have h := Tools.fold_row_hasSum (X.per i).lift (X.per (i + 1)).proj
    ((D.grid i).pred (D.C i)) x ((D.pred_abs i).row ((X.per i).lift x))
  rw [(D.mass i ((X.per i).lift x)).tsum_eq] at h
  have he := h.tsum_eq
  rw [tsum_fintype] at he
  exact he

theorem folded_normals {j i : ℕ} [∀ a, DecidableEq (X.Grp a)]
    (hX : X.IsCompatible D.grid j) (hi : i < j) :
    D.foldedK X i * D.foldedCov X i = 1 - (D.foldedAvg X i)ᵀ * (D.foldedPred X i)ᵀ ∧
    D.foldedK X i * D.foldedPred X i = (D.foldedAvg X i)ᵀ * D.foldedK X (i + 1) := by
  classical
  let g := D.grid i
  let K := convKer (D.κ i)
  let C := D.C i
  let Q := g.avg
  let T := g.pred C
  let H := g.precision (D.κ i)
  let P := fineSites (X.per i) (X.per (i + 1)) D.regular.lawful (hX i hi)
  let U := coarseSites (X.per (i + 1))
  have hK := conv_abs (D.form i)
  have hQ := avg_abs D.regular
  have hC := cov_abs (D.tower.cov i)
  have hT := D.pred_abs i
  have hH := precision_abs D.regular (D.form i)
  have hQinv : U.Invariant P Q := by
    intro γ Y x
    change g.avg (γ.val + Y) (g.mat *ᵥ γ.val + x) = _
    rw [add_comm _ Y, add_comm _ x, avg_translate]
  have hCinv : P.Invariant P C := by
    intro γ x y
    change C (g.mat *ᵥ γ.val + x) (g.mat *ᵥ γ.val + y) = _
    rw [add_comm _ x, add_comm _ y]
    exact cov_translate D.regular (D.form i) (D.tower.cov i) γ.val x y
  have hTinv : P.Invariant U T := by
    rw [show T = kerMul C (kerT Q) from pred_eq D.regular.lawful]
    exact hCinv.mul hQinv.transpose
  have hQt : P.fold U (kerT Q) = (D.foldedAvg X i)ᵀ := U.fold_transpose P hQinv
  have hHfold : (P.fold P H : Matrix (X.Grp i) (X.Grp i) ℝ) =
      D.foldedK X i + (D.foldedAvg X i)ᵀ * D.foldedAvg X i := by
    change P.fold P (g.precision (D.κ i)) = _
    rw [precision_eq D.regular.lawful, P.fold_add P hK (hQ.transpose.mul hQ).2,
      P.fold_mul U P hQ.transpose hQ hQinv, hQt]
    change (fun x y => D.foldedK X i x y +
      kerMul ((D.foldedAvg X i)ᵀ) (D.foldedAvg X i) x y) = _
    rw [kerMul_matrix]
    rfl
  have hfold := P.fold_mul P P hH hC hCinv
  change P.fold P (kerMul (g.precision (D.κ i)) C) = _ at hfold
  rw [(D.tower.cov i).right, hHfold] at hfold
  have hone : P.fold P kerOne = (1 : Matrix (X.Grp i) (X.Grp i) ℝ) := by
    change foldKernel (X.per i).lift (X.per i).proj kerOne = _
    rw [ObsFold.fold_one]
    exact kerOne_matrix
  rw [hone] at hfold
  change (1 : Matrix (X.Grp i) (X.Grp i) ℝ) =
    kerMul (D.foldedK X i + (D.foldedAvg X i)ᵀ * D.foldedAvg X i) (D.foldedCov X i) at hfold
  rw [kerMul_matrix] at hfold
  have hCF : (D.foldedCov X i)ᵀ = D.foldedCov X i := by
    have hsym : kerT C = C := funext fun x => funext fun y => D.symmetric i y x
    have h := P.fold_transpose P hCinv
    rw [hsym] at h
    exact h.symm
  have hPF : D.foldedPred X i = D.foldedCov X i * (D.foldedAvg X i)ᵀ := by
    change P.fold U T = _
    rw [show T = kerMul C (kerT Q) from pred_eq D.regular.lawful,
      P.fold_mul P U hC hQ.transpose hQinv.transpose, hQt]
    exact kerMul_matrix _ _
  have hPT : (D.foldedPred X i)ᵀ = D.foldedAvg X i * D.foldedCov X i := by
    rw [hPF, Matrix.transpose_mul, Matrix.transpose_transpose, hCF]
  constructor
  · rw [Matrix.add_mul, Matrix.mul_assoc, ← hPT] at hfold
    rw [hfold]
    abel
  · have hKn : convKer (g.nextForm C) = convKer (D.κ (i + 1)) := by rw [D.tower.next i]
    have hKnAbs := conv_abs (D.form (i + 1))
    have hKnInv : U.Invariant U (convKer (D.κ (i + 1))) := by
      intro γ x y
      change D.κ (i + 1) (γ.val + y - (γ.val + x)) = _
      rw [add_sub_add_left_eq_sub]
      rfl
    have hKP := (NormalEquations.proof D.A D.F g D.regular (D.κ i) C
      (D.form i) (D.tower.cov i)).1
    rw [hKn] at hKP
    have he := congrArg (P.fold U) hKP
    rw [P.fold_mul P U hK hT hTinv, P.fold_mul U U hQ.transpose hKnAbs hKnInv, hQt] at he
    change kerMul (D.foldedK X i) (D.foldedPred X i) =
      kerMul ((D.foldedAvg X i)ᵀ) (D.foldedK X (i + 1)) at he
    rw [kerMul_matrix, kerMul_matrix] at he
    exact he

end TraceTower
end SigmaModel.ObsTrace
