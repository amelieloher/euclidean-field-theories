import Comparator.M1.Transport
import YMFlow.M1.Proofs.All

/-!
# Comparator Solution `M1`

Complete: a `YMFlowChallenge.Construction` is mapped fieldwise to the project's (`Transport.Construction.toP`,
`Comparator.M1.Transport`), and the project's `YMFlow.M1.Final.MainM1` at the image is the statement: `MainM1.Stmt`
reads only fields of the construction, which the map copies, so the two statements are definitionally equal.

The statement is that of `Comparator.M1.Challenge`, over the vocabulary of `Comparator.M1.SolutionBasic` (namespace
`YMFlowChallenge`). The proof is the project's closed theorem `YMFlow.M1.Final.MainM1`, transported.
-/

namespace YMFlowChallenge

/-- **The root of M1** (Statement 9.7 of the working note for M1, `YMFlow.MainM1.Stmt`), for every construction, with the
binders of `YMFlow.M1.Final.MainM1` (`lean/YMFlow/M1/Proofs/All.lean`). -/
theorem rootM1 :
    ∀ (N : ℕ) (η : ℝ) (K : Construction N (min (1 / 4) (η / 6))), MainM1.Stmt N η K :=
  fun N η K => YMFlow.M1.Final.MainM1 N η (Transport.Construction.toP K)

end YMFlowChallenge
