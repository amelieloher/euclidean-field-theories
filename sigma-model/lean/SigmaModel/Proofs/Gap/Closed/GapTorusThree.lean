module

public import SigmaModel.Proofs.Cal.SamplingIncrements.Closed
public import SigmaModel.Proofs.Del.Assembled.Closed.DelRegularRemoval
public import SigmaModel.Proofs.Del.ChildFaces.Frame
public import SigmaModel.Proofs.Del.DiskChange.Closed.DelDiskChange
public import SigmaModel.Proofs.Del.Insertion.Closed.DelInsertion
public import SigmaModel.Proofs.Gap.Absorb.Proof
public import SigmaModel.Proofs.Gap.Assembled.Closed.GapLastThree
public import SigmaModel.Proofs.Gap.Closed.GapActualResample
public import SigmaModel.Proofs.Gap.Closed.GapChainReadout
public import SigmaModel.Proofs.Gap.Closed.GapDiskFiniteness
public import SigmaModel.Proofs.Gap.NormalizeThree.Proof
public import SigmaModel.Proofs.Gap.Products.InsertionProduct
public import SigmaModel.Proofs.Gap.Products.ThreeWeightedSum
public import SigmaModel.Proofs.Gap.Sums.ScaleSums
public import SigmaModel.Proofs.Gap.Sums.TerminalScale
public import SigmaModel.Proofs.Gap.TorusThree
public import SigmaModel.Proofs.Grad.LocalFun.Reading

/-! `GapTorusThree.Stmt`: the inputs of `GapTorusThree.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapTorusThree.Stmt` without open inputs. -/
theorem GapTorusThree.proof : GapTorusThree.Stmt :=
  GapTorusThree.proof_of
    SigmaModel.GapChainReadout.proof
    SigmaModel.GapActualResample.proof
    SigmaModel.GapLastThree.proof
    SigmaModel.CalSamplingIncrements.proof
    SigmaModel.DelRegularRemoval.proof
    SigmaModel.DelInsertion.proof
    SigmaModel.DelDiskChange.proof
    SigmaModel.DelFrameExists.proof
    SigmaModel.GapDiskFiniteness.proof
    SigmaModel.GapScaleSums.proof
    SigmaModel.GapTerminalScale.proof
    SigmaModel.GapInsertionProduct.proof
    SigmaModel.GapThreeWeightedSum.proof
    SigmaModel.GapNormalizeThree.proof
    SigmaModel.GapCostAbsorb.proof
    SigmaModel.GradLocalFunReading.proof

end SigmaModel
