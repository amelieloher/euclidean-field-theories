import Comparator.TheoremM1.SolutionBasic
import YMFlowBridge.TheoremM1

/-!
# Comparator Solution `TheoremM1`

Complete: the closed theorem `YMFlowBridge.theoremM1` exists, and its statement is definitionally equal to the
Challenge's (checked by the kernel).

The statement is that of `Comparator.TheoremM1.Challenge`, over the vocabulary of
`Comparator.TheoremM1.SolutionBasic` (namespace `YMFlowChallenge`). The proof is the project's closed theorem
`YMFlowBridge.theoremM1`: the two statements are definitionally equal (every definition of the vocabulary is the
project's, read in another namespace).
-/

namespace YMFlowChallenge

/-- **Theorem M1** (the working note for M1, Section 1), for every `N ≥ 2`: the statement `YMFlow.TheoremM1`
(`lean/YMFlow/Statements/TheoremM1.lean`). -/
theorem theoremM1 :
    TheoremM1 := by
  exact YMFlowBridge.theoremM1

end YMFlowChallenge
