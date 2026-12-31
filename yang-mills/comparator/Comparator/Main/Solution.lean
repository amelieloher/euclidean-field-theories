import Comparator.Main.Transport

/-!
# Comparator Solution `Main`

Complete: the project's `Bridge.Final.T11` together with `CoreMain K` for every `K`, from
`YMFlow.M456.coreMain_of_roots` and the roots of M2, M3, M5 and M6 (as in `YMFlowBridge.theoremA`), is
transported to the Challenge's vocabulary by the tactic `transport` (`Comparator.Main.Transport`): every structure
over which the statement quantifies is mapped fieldwise (`Construction.toP`, `Construction.ofP`, `LocalAction.toP`,
`LocalAction.ofP`, `Flow.toP`, `Flow.ofP`, `Decomp.toP`, `Decomp.ofP`, `BlockParams.toP`, `BlockParams.ofP`), and
every other part of the two statements is definitionally equal (checked by the kernel).

The statement is that of `Comparator.Main.Challenge`, over the vocabulary of `Comparator.Main.SolutionBasic`
(namespace `YMFlowChallenge`). The proof is the project's `Bridge.Final.T11` and `YMFlow.M456.coreMain_of_roots`
(there is no `YMFlowBridge.main`), transported.
-/

namespace YMFlowChallenge

open YMFlowChallenge.Transport

/-- **The main theorems** (Theorems A-F and Corollaries c.clock and c.exit of the paper, the joint statement `CoreMain`
of `lean/YMFlow/Paper/Defs/Main.lean`): the Bridge's root `Bridge.T11.Stmt`
(`bridge/YMFlowBridge/Assembly.lean`: a construction exists for every `N ≥ 2` and `0 < ε ≤ 1/4`), and `CoreMain K`
for every construction `K`. -/
theorem main :
    (∀ N, 2 ≤ N → ∀ ε, 0 < ε → ε ≤ 1/4 → Nonempty (YMFlowChallenge.Construction N ε)) ∧
    ∀ (N : ℕ) (ε : ℝ) (K : Construction N ε), CoreMain K := by
  transport
    (⟨Bridge.Final.T11, fun N ε K => YMFlow.M456.coreMain_of_roots K (YMFlow.M2.Final.Root N ε K)
      (YMFlow.M3.Final.Root N ε K)
      (YMFlow.M456.Proofs.RootM5.proof N ε K (YMFlow.M456.Final.TheoremD N ε K) (YMFlow.M3.Final.Root N ε K))
      (YMFlow.M456.Proofs.RootM6.proof N ε K (YMFlow.M456.Final.TheoremE N ε K) (YMFlow.M3.Final.Root N ε K))⟩ :
      Bridge.T11.Stmt ∧ ∀ (N : ℕ) (ε : ℝ) (K : YMFlow.Construction N ε), YMFlow.CoreMain K)
    using Construction.toP Construction.ofP LocalAction.toP LocalAction.ofP Flow.toP Flow.ofP Decomp.toP Decomp.ofP
      BlockParams.toP BlockParams.ofP

end YMFlowChallenge
