module

public import YMFlow.Lib.Misc.RL2
public import YMFlow.Lib.Misc.Misc06

/-!
# YMFlow.Lib.Misc.RS1

Library subject `Misc`: shared declarations,
copied here unchanged except for their names. Source:

- `YMFlow.M3.Proofs.Reduction.Kn` (`chiR_zero`, `chiR_one`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow

section Chi

variable {χ : ℝ → ℝ} (hχ : IsCutoff χ)
include hχ

theorem chiR_zero {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (h : 2 * R ≤ enorm4 x) : chiR χ R x = 0 := by
  refine hχ.2.2.2 _ ?_
  rw [esq_eq_sq, le_div_iff₀ (by positivity)]
  nlinarith

theorem chiR_one {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (h : enorm4 x ≤ R) : chiR χ R x = 1 := by
  refine hχ.2.2.1 _ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg R)) ?_
  rw [esq_eq_sq, div_le_one (by positivity)]
  have := enorm4_nonneg x
  nlinarith

end Chi

end YMFlow.Lib.Misc
