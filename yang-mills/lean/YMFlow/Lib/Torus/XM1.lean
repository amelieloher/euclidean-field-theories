module

public import YMFlow.M1.Defs.Forms

/-!
# YMFlow.Lib.Torus.XM1

Library subject `Torus`: one declaration for each group of copies found among the M2
proofs. Sources:

- `YMFlow.M2.Proofs.FixedField.P1.gradFin_sum` (FixedField/P1/LWard)
-/

public section

namespace YMFlow.Lib.Torus

open YMFlow

variable {N : ℕ}

/-- The finitely supported gradient commutes with finite sums. -/
theorem gradFin_sum {ι : Type} (s : Finset ι) (φ : ι → Pt ℤ →₀ Lie N) :
    gradFin (∑ a ∈ s, φ a) = ∑ a ∈ s, gradFin (φ a) := by
  ext e
  simp only [gradFin_apply, Finsupp.finsetSum_apply, grad,
    Finset.sum_sub_distrib]

end YMFlow.Lib.Torus
