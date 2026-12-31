module

public import YMFlow.Paper.Defs.AppB

/-!
# YMFlow.Lib.LatticeSym.XP1

Library subject `LatticeSym`: a declaration used by other proofs,
copied here unchanged except for its namespace. Source:

- `YMFlow.M3.Proofs.Compare.Dcov` (`inCoarseZ_shift`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.LatticeSym

open YMFlow

/-- The columns of `bℤ⁴` are invariant under the coarse translations. -/
theorem inCoarseZ_shift (b : ℕ) (x u : Pt ℤ) : InCoarseZ b (x + coarseZ b u) ↔ InCoarseZ b x := by
  unfold InCoarseZ
  refine forall_congr' fun i => ?_
  simp only [Pi.add_apply, coarseZ]
  exact dvd_add_left (dvd_mul_right _ _)

end YMFlow.Lib.LatticeSym
