module

public import SigmaModel.Statements.Step.RawTransport
public import SigmaModel.Statements.Step.RawStructureAssembly
public import SigmaModel.Proofs.Step.UnitBonds.Primitive

/-!
# RawAgreement and RawStructure (L1752, L2097–L2114)

The two list comparisons follow from the output agreement of Section 5.
The raw structure assembly combines them with unit-bond retention and bulk covariance.
-/

public section

namespace SigmaModel

/-- Both raw lists agree on small lifted keys, given the Exp output agreement. -/
theorem RawAgreement.proof_of (h : OutputAgrees.Stmt) : RawAgreement.Stmt :=
  rawAgreement h

/-- Unit-bond retention, bulk covariance and both exact small-key agreements. -/
theorem RawStructure.proof_of (hA : OutputAgrees.Stmt) (hS : OutputSymmetry.Stmt) :
    RawStructure.Stmt :=
  rawStructure RawUnitBonds.proof (rawCovariance hS)
    (RawAgreement.proof_of hA false) (RawAgreement.proof_of hA true)

end SigmaModel
