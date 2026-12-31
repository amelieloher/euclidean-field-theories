module

public import SigmaModel.Proofs.Exp.Components.WeightComponents
public import SigmaModel.Proofs.Exp.Components.WeightLocal
public import SigmaModel.Statements.Exp.ProductAssembly

/-! Assembly of SelectionsLocal (L1471–L1487, L1501–L1507). -/

public section

namespace SigmaModel

theorem SelectionsLocal.proof_of (hSplit : WeightSplit.Stmt) (hLarge : LargeStep.Stmt) :
    SelectionsLocal.Stmt :=
  selectionsLocal SelectionTests.proof (WeightComponents.proof_of hSplit)
    (WeightLocal.proof_of hLarge) WeightInvariant.proof

end SigmaModel
