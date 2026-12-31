module

public import SigmaModel.Statements.Drift.FiniteParts
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# Observation matrix for DriftFiniteJointLaplace, L2195–2199
-/

public section

namespace SigmaModel.DriftFiniteJoint

open scoped Matrix

theorem average_nonneg {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [AddCommGroup X] [AddCommGroup Y] {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (P : Periods X) (P' : Periods Y) (y : Y) (x : X) :
    0 ≤ driftAverageMatrix g P P' y x := by
  classical
  unfold driftAverageMatrix
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact FreeStep.weight_nonneg hg k
  · exact le_rfl

end SigmaModel.DriftFiniteJoint
