module

public import SigmaModel.Proofs.Mob.TrialProjected.Proof
public import SigmaModel.Proofs.Mob.TrialProjected.Assembly
public import SigmaModel.Proofs.Mob.Radial.Radial
public import SigmaModel.Proofs.Mob.Closeness.Proof
public import SigmaModel.Proofs.Mob.Telescope.Proof
public import SigmaModel.Proofs.Mob.DirectionGram.Proof
public import SigmaModel.Proofs.Mob.TrialValue.Proof
public import SigmaModel.Proofs.Mob.TrialGradient.Proof
public import SigmaModel.Proofs.Mob.TrialDifference.Proof
public import SigmaModel.Proofs.Mob.DirectionGram.Pairing
public import SigmaModel.Proofs.Cost.FactorTwo.TraceRate
public import SigmaModel.Proofs.Cost.TraceLow.Proof
public import SigmaModel.Proofs.Cost.PathLength.LossProof
public import SigmaModel.Proofs.Cost.FixedRotation.Proof
public import SigmaModel.Proofs.Cost.PathMoments.Closed.CostPathMoments
public import SigmaModel.Proofs.Cost.AngleChord.Closed.CostAngleChord
public import SigmaModel.Proofs.Cost.PathLength.Closed.CostPathLength
public import SigmaModel.Proofs.Cost.Higher.Closed.CostHigherMoment
public import SigmaModel.Proofs.FormCalc.NormDual.Proof
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists

/-! MobTrialProjected and MobTrials, L5507–L5560. Compose the checked estimates
through the available conditional proofs. -/

public section

namespace SigmaModel

private theorem trace_of_copied (hCopied : CostCopiedBound.Stmt) : CostTraceRate.Stmt := by
  have hFixed := CostFixedRotation.proof_of hCopied CostHigherMoment.proof FormCalc.NormDual.proof
  have hLoss := CostPathLoss.proof_of CostPathMoments.proof CostAngleChord.proof hFixed
  exact CostTraceRate.proof_of
    (CostTraceLowMoment.proof_of RegularSetupExists.proof CostPathLength.proof hLoss)
    CostHigherMoment.proof FormCalc.TraceRatioBounds.proof

private theorem close_of_radial (hRadial : MobRadialReduction.Stmt) : MobDirectionCloseness.Stmt :=
  MobDirectionCloseness.proof_of (MobRadial.proof_of hRadial)

private theorem gram_of_close (hClose : MobDirectionCloseness.Stmt) : MobDirectionGram.Stmt :=
  MobDirectionGram.proof_of
    (MobDerivativeTelescope.proof_of hClose MobProjectionGram.proof)

private theorem difference_of_trace (hTrace : CostTraceRate.Stmt) :
    MobTrialProjectedDifference.Stmt :=
  MobTrialProjectedDifference.proof_of hTrace MobWaveScales.proof Bg.FormComplexify.proof

theorem MobTrialProjected.proof_of (hRadial : MobRadialReduction.Stmt)
    (hCopied : CostCopiedBound.Stmt) : MobTrialProjected.Stmt := by
  have hTrace := trace_of_copied hCopied
  have hClose := close_of_radial hRadial
  exact MobTrialProjectedProof.from_estimates (difference_of_trace hTrace) hTrace
    hClose (gram_of_close hClose)

theorem MobTrials.proof_of (hRadial : MobRadialReduction.Stmt)
    (hCopied : CostCopiedBound.Stmt) : MobTrials.Stmt := by
  have hTrace := trace_of_copied hCopied
  have hClose := close_of_radial hRadial
  have hGram := gram_of_close hClose
  have hDiff := difference_of_trace hTrace
  have hValue := MobTrialValue.proof_of MobWaveScales.proof hClose
  have hGrad := MobTrialGradient.proof_of hGram MobMeanCloseness.proof MobWaveScales.proof
  have hPair := MobTrialPairing.proof_of hGrad hDiff hClose
  have hProj := MobTrialProjected.proof_of hRadial hCopied
  exact MobTrialProjectedProof.assemble_trials hValue hGrad hDiff hProj hPair

end SigmaModel
