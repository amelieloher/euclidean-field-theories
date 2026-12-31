import Comparator.M2.Transport

/-!
# Comparator Solution `M2`

Complete: the project's `YMFlow.M2.Final.Root` is transported to the Challenge's vocabulary by the tactic
`transport` (`Comparator.M2.Transport`): every structure over which the statement quantifies is mapped fieldwise
(`Construction.toP`, `Construction.ofP`, `LocalAction.toP`, `LocalAction.ofP`, `Flow.toP`, `Flow.ofP`), and every
other part of the two statements is definitionally equal (checked by the kernel).

The statement is that of `Comparator.M2.Challenge`, over the vocabulary of `Comparator.M2.SolutionBasic` (namespace
`YMFlowChallenge`). The proof is the project's closed theorem `YMFlow.M2.Final.Root`, transported.
-/

namespace YMFlowChallenge

open YMFlowChallenge.Transport

/-- **The root of M2** (`YMFlow.M2.Root.Stmt`), for every construction `K : Construction N ε`, with the binders of the
composed roots (`YMFlow.M2.Final.Root`). -/
theorem rootM2 :
    ∀ (N : ℕ) (ε : ℝ) (K : Construction N ε), M2.Root.Stmt N ε K := by
  transport
    YMFlow.M2.Final.Root
    using Construction.toP Construction.ofP LocalAction.toP LocalAction.ofP Flow.toP Flow.ofP

end YMFlowChallenge
