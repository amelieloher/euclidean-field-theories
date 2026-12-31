module

public import YMFlow.M2.Statements.Heat
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.SUChart.SUChart04

/-!
# x.heatops: the corrected degree invariant
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem deg_clause (N : ℕ) : HeatOps.Deg N := by
  intro Fi Co Γ Y hY
  have key : ∀ j, 1 ≤ j → ∀ k d, 1 ≤ d → ¬ Lib.SUChart.DegInv j k d → heatU Γ Y j k d = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j IH =>
      intro hj k d hd hn
      rw [Lib.Gaussian.heatU_eq]
      exact Lib.SUChart.deg_step Γ Y hY j hj (fun i hi hi1 => IH i hi hi1) k d hd hn
  intro j k d hj hd hne
  by_contra hc
  exact hne (key j hj k d hd hc)

end YMFlow.M2.Proofs.HeatOps
