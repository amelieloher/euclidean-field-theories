module

public import SigmaModel.Proofs.Drift.OneStep.QuarticFold
import SigmaModel.Proofs.Drift.OneStep.Ward
import SigmaModel.Proofs.Drift.Schur.Input
public import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Folded differences in the leading quartic comparison

At L2418 the Ward identity for a difference uses the difference of the
leading Hessians, even though the prediction is held fixed.
-/

public section

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

private theorem abs_kernel_summable {h : ℝ} {κ : Lattice → ℝ} (hh : 0 ≤ h)
    (h : Summable (fun x => |κ x| * Real.exp (h * latticeSize x))) :
    Summable (fun x => |κ x|) :=
  h.of_nonneg_of_le (fun _ => abs_nonneg _) fun _ =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hh (Finset.sum_nonneg fun _ _ => abs_nonneg _)))

/-- Scalar convolution differences commute with the one-lift fold. -/
theorem fold_conv_sub {X : Type} [AddCommGroup X] (P : Periods X)
    {κ κ' : Lattice → ℝ}
    (hk : Summable (fun x => |κ x|)) (hk' : Summable (fun x => |κ' x|)) :
    foldKernel P.lift P.proj (convKer (κ - κ')) =
      foldKernel P.lift P.proj (convKer κ) - foldKernel P.lift P.proj (convKer κ') := by
  funext x y
  have h₁ := (Equiv.subRight (P.lift x)).summable_iff.mpr hk
  have h₂ := (Equiv.subRight (P.lift x)).summable_iff.mpr hk'
  change Summable (fun z => |κ (z - P.lift x)|) at h₁
  change Summable (fun z => |κ' (z - P.lift x)|) at h₂
  exact (h₁.of_abs.subtype _).tsum_sub (h₂.of_abs.subtype _)

/-- At arity four only the Hessian and quartic enter Ward's identity. -/
theorem quartic_ward_congr {d : ℕ} {X : Type} [DecidableEq X]
    {T T' : DriftTensors d X} (hK : T.K = T'.K) (hF : T.F = T'.F) :
    HasDriftWardAt T 3 ↔ HasDriftWardAt T' 3 := by
  have he : ({1, 3} : Finset ℕ).filter (fun l => l < 3) = {1} := by decide
  simp only [HasDriftWardAt, driftWardRemainder, he, Finset.sum_singleton,
    DriftTensors.entry, hK, hF]

/-- The folded quartic difference and the folded scalar difference satisfy
the four-slot Ward identity whenever the original inputs do. -/
theorem folded_difference_ward {d : ℕ} {X : Type} [AddCommGroup X] [DecidableEq X]
    (P : Periods X) {h : ℝ} (hh : 0 < h) {κ κ' : Lattice → ℝ}
    {T T' : DriftTensor d Lattice 4} (hT : IsDriftTensor h T) (hT' : IsDriftTensor h T')
    (hk : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (hk' : Summable (fun x => |κ' x| * Real.exp (h * latticeSize x)))
    (hW : HasDriftWardAt ((quarticInput κ T).fold P) 3)
    (hW' : HasDriftWardAt ((quarticInput κ' T').fold P) 3) :
    HasDriftWardAt ((quarticInput (κ - κ') (T - T')).fold P) 3 := by
  have hWdiff := ward_difference _ _ hW hW'
  apply (quartic_ward_congr ?_ ?_).mpr hWdiff
  · exact fold_conv_sub P (abs_kernel_summable hh.le hk) (abs_kernel_summable hh.le hk')
  · exact foldTensor_sub P hh hT hT'

end SigmaModel.DriftMapOneStepBounds
