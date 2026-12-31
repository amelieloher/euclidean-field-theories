module

public import SigmaModel.Statements.Pin.Growth
public import SigmaModel.Proofs.Bg.Lattice.Sums.Recurrences

/-! PinBackwardGrowth, L4661–L4666 and L4679–L4682. Apply discrete Gronwall with
the weights scaled by C. -/

public section

open scoped BigOperators

namespace SigmaModel

theorem PinBackwardGrowth.proof : PinBackwardGrowth.Stmt := by
  intro k w H C hC hw _ h i hi
  have hRec : ∀ j ≤ k, H j ≤ C + ∑ l ∈ Finset.Ico j k, (C * w l) * H (l + 1) := by
    intro j hj
    simpa only [mul_assoc, ← Finset.mul_sum] using h j hj
  have hBound := Bg.DiscreteGronwall.proof k C (fun l => C * w l) H hC
    (fun l hl => mul_nonneg hC (hw l hl)) hRec i i le_rfl hi
  simpa only [← Finset.mul_sum] using hBound

end SigmaModel
