import Comparator.M3.Transport

/-!
# Comparator Solution `M3`

Complete: the project's `YMFlow.M3.Final.Root` is transported to the Challenge's vocabulary by the tactic
`transport` (`Comparator.M3.Transport`): every structure over which the statement quantifies is mapped fieldwise
(`Construction.toP`, `Construction.ofP`, `LocalAction.toP`, `LocalAction.ofP`), and every other part of the two
statements is definitionally equal (checked by the kernel).

The statement is that of `Comparator.M3.Challenge`, over the vocabulary of `Comparator.M3.SolutionBasic` (namespace
`YMFlowChallenge`). The proof is the project's closed theorem `YMFlow.M3.Final.Root`, transported.
-/

namespace YMFlowChallenge

open YMFlowChallenge.Transport

/-- **The root of M3** (`YMFlow.M3.Root.Stmt`), for every construction `K : Construction N ε`, with the binders of the
composed roots (`YMFlow.M3.Final.Root`). -/
theorem rootM3 :
    ∀ (N : ℕ) (ε : ℝ) (K : Construction N ε), M3.Root.Stmt N ε K := by
  transport
    YMFlow.M3.Final.Root
    using Construction.toP Construction.ofP LocalAction.toP LocalAction.ofP

end YMFlowChallenge
