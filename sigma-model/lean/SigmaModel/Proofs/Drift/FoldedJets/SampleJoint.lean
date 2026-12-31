module

public import SigmaModel.Proofs.Drift.FoldedJets.CommonPhase
public import SigmaModel.Proofs.Drift.FoldedJets.CoordinateScaling
import all SigmaModel.Proofs.Drift.FoldedJets.CutoffCoordinates
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-!
# Joint smoothness of scaled output and noise readouts,
L2219–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets

open DriftFinite

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] {d : ℕ} (I : SigmaModel.FormalInput X Y)

omit [Fintype X] [DecidableEq X] in
omit [AddCommGroup Y] in
theorem out_field_smooth {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (Y → Amb d) => fun y => outBase (p.2 y) p.1) :=
  smooth_field_local (fun (_ : Y) => @outBaseJoint d) fun _ => out_base_joint_smooth

omit [Fintype X] [DecidableEq X] in
theorem ref_joint_smooth {r : ℕ∞} (x : X) :
    ContDiff ℝ r (fun p : ℝ × (Y → Amb d) => scaledRef I p.2 p.1 x) := by
  unfold scaledRef
  have h : ContDiff ℝ r (fun p : ℝ × (Y → Amb d) => outBase (p.2 (I.parent x)) p.1) :=
    ((contDiff_apply _ _ (I.parent x)).comp (out_field_smooth (Y := Y) (r := r)))
  exact contDiff_const.add (contDiff_fst.smul h)

omit [DecidableEq X] in
theorem offset_joint_smooth {r : ℕ∞} (s : RowOf X ⊕ Y) :
    ContDiff ℝ r (fun p : ℝ × (Y → Amb d) => scaledOffset I p.2 p.1 s) := by
  have hout (y : Y) : ContDiff ℝ r (fun p : ℝ × (Y → Amb d) => outBase (p.2 y) p.1) :=
    (contDiff_apply _ _ y).comp (out_field_smooth (Y := Y) (r := r))
  unfold scaledOffset
  apply ContDiff.sub
  · cases s with
    | inl s => exact ContDiff.sum fun x _ => (hout (I.parent x)).const_smul _
    | inr y => exact contDiff_const
  · exact ContDiff.sum fun s _ => (ContDiff.sum fun y _ => (hout y).const_smul _).const_smul _

omit [DecidableEq X] in
theorem mean_joint_smooth {r : ℕ∞} (x : X) :
    ContDiff ℝ r (fun p : ℝ × (Y → Amb d) => scaledMean I p.2 p.1 x) := by
  let E := ℝ × (Y → Amb d)
  have h (y : X) : ContDiff ℝ r (fun p : E =>
      tang (scaledRef I p.2 p.1 y) (∑ s, I.full s y • scaledOffset I p.2 p.1 s)) :=
    smooth_tang (ref_joint_smooth I y)
      (ContDiff.sum fun s _ => (offset_joint_smooth I s).const_smul _)
  unfold scaledMean
  exact (smooth_tang (ref_joint_smooth I x)
    (ContDiff.sum fun y _ => (h y).const_smul _)).neg

theorem parent_lin_joint_smooth {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (Y → Amb d) => parentLin I p.2 p.1) :=
  sample_lin_smooth.comp (contDiff_pi.mpr fun x => ref_joint_smooth I x)

theorem parent_sample_joint_smooth {r : ℕ∞} :
    ContDiff ℝ r (fun p : (ℝ × (Y → Amb d)) × (X × Fin (d+1) → ℝ) =>
      parentLin I p.1.2 p.1.1 p.2 + scaledMean I p.1.2 p.1.1) := by
  have hl : ContDiff ℝ r (fun p : (ℝ × (Y → Amb d)) × (X × Fin (d+1) → ℝ) =>
      parentLin I p.1.2 p.1.1) := (parent_lin_joint_smooth I).comp contDiff_fst
  have hm : ContDiff ℝ r (fun p : ℝ × (Y → Amb d) => scaledMean I p.2 p.1) :=
    contDiff_pi.mpr fun x => mean_joint_smooth I x
  exact (hl.clm_apply contDiff_snd).add (hm.comp contDiff_fst)

end

end SigmaModel.DriftFoldedJets
