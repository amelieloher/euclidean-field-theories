module

public import YMFlow.Paper.Defs.AppBFun

/-!
# YMFlow.Lib.Resolvent.RS2

Library subject `Resolvent`: a declaration used by other proofs,
copied here unchanged except for its namespace. Source:

- `YMFlow.M3.Proofs.Reduction.Mc` (`eval_cutoff`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open YMFlow

variable {N : ℕ}

section Cut

variable {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {ψ : (Dir → ℝ) → ℝ} {F : TKer N S S'}

theorem eval_cutoff (t : ℝ) (s : S) (s' : S') :
    (F.cutoff dS dS' ψ).eval t s s' = ψ (dS.pos s - dS'.pos s') • F.eval t s s' := by
  simp only [TKer.eval, TKer.cutoff, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ => smul_comm _ _ _

end Cut

end YMFlow.Lib.Resolvent
