module

public import SigmaModel.Proofs.Drift.FoldedJets.ParentPhase
public import SigmaModel.Proofs.Drift.FoldedJets.SampleLinear
public import SigmaModel.Proofs.Drift.FoldedJets.NormalizedIntegral
public import SigmaModel.Proofs.Drift.FoldedJets.ChartReadout
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-!
# The conditional perturbation in the common pole chart, L2250–2263.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open DriftFinite
open scoped Matrix

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] {d : ℕ} (I : SigmaModel.FormalInput X Y) (v : Y → Amb d)

def commonRef : X → Sph (d+1) := fun _ => DriftMeanCoordinates.pole d

def commonOffset : RowOf X ⊕ Y → Amb (d+1) :=
  Sum.elim (fun _ => 0) fun y => liftTail (v y)

def commonMean : X → Amb (d+1) :=
  tangentMean (Matrix.of I.full) (Matrix.of I.ops.cov) (commonRef (X := X) (d := d))
    (commonOffset (X := X) v)

def commonLin : (X × Fin (d+1) → ℝ) →L[ℝ] (X → Amb (d+1)) :=
  sampleLin fun _ => pole d

def commonPhase (κ : Lattice → ℝ) (g : ℝ) (w : X → Amb (d+1)) : ℝ :=
  scaledCoarse I v g - commonCost I v κ g (fun x => readTail (w x)) +
    (affineNorm (Matrix.of I.full) (commonOffset (X := X) v) w -
      affineNorm (Matrix.of I.full) (commonOffset (X := X) v) (commonMean I v))/2 -
    (∑ x, areaLog (g^2*‖w x‖^2))/2

omit [Fintype Y] in
theorem common_ref_radial :
    radialError (Matrix.of I.ops.cov) (commonRef (X := X) (d := d)) = 0 := by
  ext x y
  simp [radialError, commonRef]

theorem common_sample (z : X × Fin (d+1) → ℝ) :
    sampleScaled (commonRef (X := X) (d := d)) (Matrix.of I.full) (Matrix.of I.ops.cov)
      (commonOffset (X := X) v) z = commonLin (X := X) (d := d) z + commonMean I v := by
  funext x
  rw [Pi.add_apply, commonLin, sample_lin_apply]
  simp [sampleScaled, tangentSample, commonMean, commonRef, pole, DriftMeanCoordinates.pole,
    add_comm]

omit [DecidableEq X] in
theorem common_phase_smooth (κ : Lattice → ℝ) {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (X → Amb (d+1)) => commonPhase I v κ p.1 p.2) := by
  let E := ℝ × (X → Amb (d+1))
  let read (p : E) : ℝ × (X → Amb d) := (p.1,fun x => readTail (p.2 x))
  have hr : ContDiff ℝ r read :=
    contDiff_fst.prodMk (smooth_field_local (fun (_ : X) (p : ℝ × Amb (d+1)) =>
      readTail p.2) (fun _ => read_tail_smooth.comp contDiff_snd))
  have hcost : ContDiff ℝ r (fun p : E => commonCost I v κ p.1 (read p).2) :=
    (common_cost_smooth I v κ).comp hr
  have hnorm : ContDiff ℝ r (fun p : E =>
      affineNorm (Matrix.of I.full) (commonOffset (X := X) v) p.2) := by
    unfold affineNorm affineField
    apply ContDiff.sum
    intro r _
    exact (contDiff_norm_sq ℝ).comp
      ((ContDiff.sum fun x _ => ((contDiff_apply _ _ x).comp contDiff_snd).const_smul _).add
        contDiff_const)
  have harea : ContDiff ℝ r (fun p : E => ∑ x, areaLog (p.1^2*‖p.2 x‖^2)) := by
    apply ContDiff.sum
    intro x _
    exact areaLog_smooth.comp ((contDiff_fst.pow 2).mul
      ((contDiff_norm_sq ℝ).comp ((contDiff_apply _ _ x).comp contDiff_snd)))
  exact ((((coarse_scaled_smooth I v).comp contDiff_fst).sub hcost).add
    ((hnorm.sub contDiff_const).div_const 2)).sub (harea.div_const 2)

end

end SigmaModel.DriftFoldedJets
