module

public import Comparator.Relaxation.Equivalence
import SigmaModel.Proofs.Gap.Assembled.Closed.TheoremGap
import SigmaModel.Proofs.Range.Assembled.Closed.TheoremRange
import SigmaModel.Proofs.Range.Assembled.Closed.TheoremTime

/-! # Proof of the relaxation comparator -/

namespace SigmaModelComparator.Relaxation

/-- The main theorems of the paper. -/
public theorem main : TheoremGap ∧ TheoremRange ∧ TheoremTime :=
  ⟨theoremGap_iff.mpr SigmaModel.TheoremGap.proof,
    theoremRange_iff.mpr SigmaModel.TheoremRange.proof,
    theoremTime_iff.mpr SigmaModel.TheoremTime.proof⟩

end SigmaModelComparator.Relaxation
