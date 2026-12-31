import Comparator.M4.Transport

/-!
# Comparator Solution `M4`

Complete: the project's `YMFlow.M456.Final.CgmMatrix` is transported to the Challenge's vocabulary by the tactic
`transport` (`Comparator.M4.Transport`): every structure over which the statement quantifies is mapped fieldwise
(`Construction.toP`, `Construction.ofP`, `LocalAction.toP`, `LocalAction.ofP`, `Flow.toP`, `Flow.ofP`,
`PertFlow.toP`, `PertFlow.ofP`), and every other part of the two statements is definitionally equal (checked by the
kernel).

The statement is that of `Comparator.M4.Challenge`, over the vocabulary of `Comparator.M4.SolutionBasic` (namespace
`YMFlowChallenge`). The proof is the project's closed theorem `YMFlow.M456.Final.CgmMatrix`, transported.
-/

namespace YMFlowChallenge

open YMFlowChallenge.Transport

/-- **The root of M4, Corollary 4.3 (c.matrix, the paper, 04-energy.tex:86-100)**
(`YMFlow.M456.CgmMatrix.Stmt`), for every construction `K : Construction N ε`, with the binders of the composed
roots (`YMFlow.M456.Final.CgmMatrix`). -/
theorem rootM4 :
    ∀ (N : ℕ) (ε : ℝ) (K : Construction N ε), M456.CgmMatrix.Stmt N ε K := by
  transport
    YMFlow.M456.Final.CgmMatrix
    using Construction.toP Construction.ofP LocalAction.toP LocalAction.ofP Flow.toP Flow.ofP PertFlow.toP
      PertFlow.ofP

end YMFlowChallenge
