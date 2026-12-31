module

public import SigmaModel.Proofs.Exp.FarResidual.CutBudget
public import SigmaModel.Statements.Obs.Scalar
public import SigmaModel.Defs.Exp.Step

/-!
# Uniform predictor rows for FarResidual (L1395–L1402)

The zeroth predictor moment retains its row budget under periodization.
-/

public section

namespace SigmaModel.FarResidual

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G')

theorem pred_row_budget {a B C : ℝ} (ha : 0 ≤ a)
    (h : KernelLe (fun x Y => X.g.centreDist x Y / X.g.side) a X.O.pred B C) :
    RowBudget X.ker.pred B := by
  intro x
  have h' := h.1 (X.T.lift x)
  simp only [Real.norm_eq_abs] at h'
  have hle (Y : Lattice) : |X.O.pred (X.T.lift x) Y| ≤
      Real.exp (a * (X.g.centreDist (X.T.lift x) Y / X.g.side)) *
        |X.O.pred (X.T.lift x) Y| :=
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha
      (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))))
  have hs := h'.1.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  have hb := (hs.tsum_le_tsum hle h'.1).trans h'.2
  exact ⟨(fold_row_bound X.T'.proj hs).1, (fold_row_bound X.T'.proj hs).2.trans hb⟩

end SigmaModel.FarResidual
