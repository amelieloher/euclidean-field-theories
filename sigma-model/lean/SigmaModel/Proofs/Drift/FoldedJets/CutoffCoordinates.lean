module

public import SigmaModel.Proofs.Drift.FoldedJets.ScaledFields
public import SigmaModel.Proofs.Drift.FoldedJets.FieldSmooth
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-!
# Scaled projection coordinates on the two overlapping graph charts,
L2219–2236. Both cutoff coordinates include the chart's own tangent field.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open DriftFinite

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X]
    {d : ℕ} (I : SigmaModel.FormalInput X Y) (v : Y → Amb d)

def commonProjection (g : ℝ) (w : X → Amb (d+1)) : X → Amb (d+1) :=
  fun x => tang (pole d) (parentBase (v (I.parent x)) g (w x))

def parentProjection (g : ℝ) (w : X → Amb (d+1)) : X → Amb (d+1) :=
  fun x => tang (scaledRef I v g x)
    (outBase (readTail (w x)) g - outBase (v (I.parent x)) g)

def outBaseJoint {d : ℕ} (p : ℝ × Amb d) : Amb (d+1) :=
  outBase p.2 p.1

theorem out_base_joint_smooth {d : ℕ} {r : ℕ∞} : ContDiff ℝ r (@outBaseJoint d) := by
  have hs : ContDiff ℝ r (fun p : ℝ × Amb d => p.1^2 * ‖p.2‖^2) :=
    (contDiff_fst.pow 2).mul ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hh := height_smooth.comp hs
  have hl : ContDiff ℝ r (fun u : Amb d => liftTail u) := by
    unfold liftTail
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1) => ℝ)).symm
    apply L.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => exact contDiff_const
    | succ i => exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hd (z : ℝ × Amb d) : 1 + height (z.1^2 * ‖z.2‖^2) ≠ 0 := by
    unfold height
    linarith [Real.sqrt_nonneg (1-clipped (z.1^2 * ‖z.2‖^2))]
  unfold outBaseJoint outBase
  exact (((contDiff_fst.neg.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)).div
    (contDiff_const.add hh) hd).smul contDiff_const).add (hl.comp contDiff_snd)

private theorem smooth_tang {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {r : ℕ∞} {a b : E → Amb n}
    (ha : ContDiff ℝ r a) (hb : ContDiff ℝ r b) :
    ContDiff ℝ r (fun p => tang (a p) (b p)) :=
  hb.sub ((ha.inner ℝ hb).smul ha)

theorem common_projection_smooth {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (X → Amb (d+1)) => commonProjection I v p.1 p.2) := by
  let f : X → ℝ × Amb (d+1) → Amb (d+1) := fun x p =>
    tang (pole d) (parentBase (v (I.parent x)) p.1 p.2)
  have h (x : X) : ContDiff ℝ r (f x) :=
    smooth_tang contDiff_const (parent_base_smooth (r := r) _)
  exact smooth_field_local f h

theorem parent_projection_smooth {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (X → Amb (d+1)) => parentProjection I v p.1 p.2) := by
  let f : X → ℝ × Amb (d+1) → Amb (d+1) := fun x p =>
    tang (scaledRef I v p.1 x)
      (outBase (readTail p.2) p.1 - outBase (v (I.parent x)) p.1)
  have h (x : X) : ContDiff ℝ r (f x) := by
    have htail : ContDiff ℝ r (fun p : ℝ × Amb (d+1) => (p.1, readTail p.2)) :=
      contDiff_fst.prodMk (read_tail_smooth.comp contDiff_snd)
    have hbase : ContDiff ℝ r (fun p : ℝ × Amb (d+1) =>
        outBase (readTail p.2) p.1) := out_base_joint_smooth.comp htail
    exact smooth_tang ((scaled_ref_smooth I v x).comp contDiff_fst)
      (hbase.sub ((out_base_smooth (v (I.parent x))).comp contDiff_fst))
  exact smooth_field_local f h

end

end SigmaModel.DriftFoldedJets
