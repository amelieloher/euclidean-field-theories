import Comparator.M5.Transport

/-!
# Comparator Solution `M5`

Complete: the project's root of M5, `YMFlow.M456.Proofs.RootM5.proof` applied to `YMFlow.M456.Final.TheoremD` and
`YMFlow.M3.Final.Root` (the term that `all --write` would generate as `YMFlow.M456.Final.RootM5`), is
transported to the Challenge's vocabulary by the tactic `transport` (`Comparator.M5.Transport`): every structure
over which the statement quantifies is mapped fieldwise (`Construction.toP`, `Construction.ofP`, `LocalAction.toP`,
`LocalAction.ofP`, `Flow.toP`, `Flow.ofP`, `Decomp.toP`, `Decomp.ofP`, `BlockParams.toP`, `BlockParams.ofP`), and
every other part of the two statements is definitionally equal (checked by the kernel).

The statement is that of `Comparator.M5.Challenge`, over the vocabulary of `Comparator.M5.SolutionBasic` (namespace
`YMFlowChallenge`). The proof is the project's root of M5 (`YMFlow.M456.Final.RootM5` does not exist; see
above), transported.
-/

namespace YMFlowChallenge

open YMFlowChallenge.Transport

/-- **The root of M5** (`YMFlow.M456.RootM5.Stmt`), for every construction `K : Construction N ε`, with the binders of
the composed roots (`YMFlow.M456.Final.RootM5`). -/
theorem rootM5 :
    ∀ (N : ℕ) (ε : ℝ) (K : Construction N ε), M456.RootM5.Stmt N ε K := by
  transport
    (fun (N : ℕ) (ε : ℝ) (K : YMFlow.Construction N ε) =>
      YMFlow.M456.Proofs.RootM5.proof N ε K (YMFlow.M456.Final.TheoremD N ε K) (YMFlow.M3.Final.Root N ε K))
    using Construction.toP Construction.ofP LocalAction.toP LocalAction.ofP Flow.toP Flow.ofP Decomp.toP Decomp.ofP
      BlockParams.toP BlockParams.ofP

end YMFlowChallenge
