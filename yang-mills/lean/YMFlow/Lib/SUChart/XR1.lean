module

public import YMFlow.Defs.Group

/-!
# YMFlow.Lib.SUChart.XR1

Library subject `SUChart`: a declaration with the same type in two M4–M6 proofs, copied here
unchanged except for its namespace. Source:

- `YMFlow.M456.Proofs.QuadTransfer` (`Phi.lean`: `inner_list_sum`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open YMFlow

variable {N : ℕ}

theorem inner_list_sum {β : Type} (l : List β) (f : β → Lie N) (ξ : Lie N) :
    inner ℝ (l.map f).sum ξ = (l.map fun b => inner ℝ (f b) ξ).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [inner_add_left, ih]

end YMFlow.Lib.SUChart
