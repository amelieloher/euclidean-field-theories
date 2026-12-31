module

public import Comparator.Stiffness.Equivalence
import SigmaModel.Proofs.Main.Closed.TheoremA
import SigmaModel.Proofs.Main.Closed.TheoremB
import SigmaModel.Proofs.Main.Closed.TheoremBLight
import SigmaModel.Proofs.Main.Closed.TheoremC
import SigmaModel.Proofs.Main.Closed.TheoremD
import SigmaModel.Proofs.Main.Closed.TheoremE
import SigmaModel.Proofs.Main.Closed.TheoremF
import SigmaModel.Proofs.Main.Closed.TheoremG

/-! # Proof of the stiffness comparator -/

namespace SigmaModelComparator.Stiffness

/-- The main theorems of the paper. -/
public theorem main : TheoremA ∧ TheoremB ∧ TheoremBLight ∧ TheoremC ∧ TheoremD ∧ TheoremE ∧ TheoremF ∧ TheoremG :=
  ⟨theoremA_iff.mpr SigmaModel.TheoremA.proof,
    theoremB_iff.mpr SigmaModel.TheoremB.proof,
    theoremBLight_iff.mpr SigmaModel.TheoremB.lightProof,
    theoremC_iff.mpr SigmaModel.TheoremC.proof,
    theoremD_iff.mpr SigmaModel.TheoremD.proof,
    theoremE_iff.mpr SigmaModel.TheoremE.proof,
    theoremF_iff.mpr SigmaModel.TheoremF.proof,
    theoremG_iff.mpr SigmaModel.TheoremG.proof⟩

end SigmaModelComparator.Stiffness
