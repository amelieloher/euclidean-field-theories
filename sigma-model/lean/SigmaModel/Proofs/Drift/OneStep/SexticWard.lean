module

public import SigmaModel.Proofs.Drift.OneStep.SexticOutput
public import SigmaModel.Proofs.Drift.OneStep.QuarticDifferenceInput
import SigmaModel.Proofs.Drift.OneStep.JetInputs
import SigmaModel.Proofs.Drift.OneStep.Ward
import SigmaModel.Proofs.Drift.OneStep.Symmetry
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# The folded Ward comparison for the sextic

L2392–L2396 and L2418. At the newer covariance, use the Ward relation of
the difference of the two full leading inputs.
-/

public section

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem folded_sextic_difference_ward {d : ℕ} {X : Type} [AddCommGroup X] [DecidableEq X]
    (P : Periods X) {h : ℝ} (hh : 0 < h) {k k' : Lattice → ℝ}
    {F F' : DriftTensor d Lattice 4} {G G' : DriftTensor d Lattice 6}
    (hk : Summable (fun x => |k x| * Real.exp (h * latticeSize x)))
    (hk' : Summable (fun x => |k' x| * Real.exp (h * latticeSize x)))
    (hF : IsDriftTensor h F) (hF' : IsDriftTensor h F')
    (hG : IsDriftTensor h G) (hG' : IsDriftTensor h G')
    (hW : HasDriftWardAt ((sexticInput k F G).fold P) 5)
    (hW' : HasDriftWardAt ((sexticInput k' F' G').fold P) 5) :
    HasDriftWardAt ((sexticInput (k - k') (F - F') (G - G')).fold P) 5 := by
  have hPlain {q : Lattice → ℝ}
      (hs : Summable (fun x => |q x| * Real.exp (h * latticeSize x))) :
      Summable (fun x => |q x|) :=
    hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun _ =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
        (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hWdiff := ward_difference _ _ hW hW'
  have hK := fold_conv_sub P (hPlain hk) (hPlain hk')
  have h₄ := foldTensor_sub P hh hF hF'
  have h₆ := foldTensor_sub P hh hG hG'
  simpa only [sexticInput, DriftTensors.fold, hK, h₄, h₆] using hWdiff

end SigmaModel.DriftMapOneStepBounds
