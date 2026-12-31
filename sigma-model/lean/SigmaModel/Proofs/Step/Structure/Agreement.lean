module

public import SigmaModel.Proofs.Step.Structure.CoverAgreement
public import SigmaModel.Proofs.Step.Away.EnergyTerms
public import SigmaModel.Proofs.Step.Nominal.Closed.NominalTerms
public import SigmaModel.Proofs.Exp.CoverChanges.Closed.ExpLogDisk
public import SigmaModel.Proofs.Step.Structure.RawInput

/-! RestoredAgreement, both smooth and signed-cover branches (L2108–L2137). -/

public section

namespace SigmaModel

theorem RestoredAgreement.proof : RestoredAgreement.Stmt := by
  have hRaw := StepRestoration.raw_structure
  intro cover
  cases cover
  · exact StepRestoration.restoredAgreement_smooth ExpLogDisk.proof hRaw
      EnergyTerms.proof NominalTerms.proof
  · exact StepRestoration.restoredAgreement_cover ExpLogDisk.proof hRaw
      EnergyTerms.proof NominalTerms.proof

end SigmaModel
