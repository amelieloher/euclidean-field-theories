import Comparator.TheoremA.SolutionBasic
import YMFlowBridge.TheoremA

/-!
# Comparator Solution `TheoremA`

Complete: the closed theorem `YMFlowBridge.theoremA` exists, and its statement is
definitionally equal to the Challenge's (checked by the kernel).

The statement is that of `Comparator.TheoremA.Challenge`, over the vocabulary of `Comparator.TheoremA.SolutionBasic`
(namespace `YMFlowChallenge`). The proof is the project's closed theorem `YMFlowBridge.theoremA`: the two statements
are definitionally equal (every definition of the vocabulary is the project's, read in another namespace).
-/

namespace YMFlowChallenge

/-- **Theorem A** (t.xi, the paper, 01-results.tex:25-31), for every `N ≥ 2`: the statement `YMFlow.TheoremA`
(`lean/YMFlow/Statements/TheoremA.lean`). -/
theorem theoremA :
    TheoremA := by
  exact YMFlowBridge.theoremA

end YMFlowChallenge
