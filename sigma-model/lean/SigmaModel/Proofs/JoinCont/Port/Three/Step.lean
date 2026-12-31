module

public import SigmaModel.Statements.JoinCont.StepAssembly
public import SigmaModel.Statements.JoinCont.MeanAssembly
public import SigmaModel.Proofs.Join.StepTaylor.Taylor
public import SigmaModel.Proofs.Join.Cutoff.TimeWeight
public import SigmaModel.Proofs.Join.Variation.Defect
public import SigmaModel.Proofs.Join.Variation.Variation

/-! # Regularity and weight mean of the compensated continuum step, P2:L4162–4171

Targets `JoinContStepRegular` and `JoinContWeightMean`: the assemblies of
`SigmaModel/Statements/JoinCont` applied to the proved statements of the lattice part `Join`.
-/

public section

namespace SigmaModel

/-- The compensated step keeps the field regular and depends regularly on its parameters. -/
theorem JoinContStepRegular.proof : JoinContStepRegular.Stmt :=
  joinContStepRegular_of_variation JoinVariation.proof JoinStepTaylor.proof

/-- The mean of the time-weighted defect term after one step. -/
theorem JoinContWeightMean.proof : JoinContWeightMean.Stmt :=
  JoinContMean.joinContWeightMean_of_parts JoinDefectVariation.proof JoinStepTaylor.proof
    JoinTimeWeight.proof

end SigmaModel
