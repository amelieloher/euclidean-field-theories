import Comparator.Bridge.Transport
import YMFlowBridge.Proofs.All

/-!
# Comparator Solution `Bridge`

Complete: the project's `Bridge.Final.T11` gives a `YMFlow.Construction N ε`; `Transport.Construction.ofP`
(`Comparator.Bridge.Transport`) maps it fieldwise to a `YMFlowChallenge.Construction N ε`.

The statement is that of `Comparator.Bridge.Challenge`, over the vocabulary of `Comparator.Bridge.SolutionBasic`
(namespace `YMFlowChallenge`). The proof is the project's closed theorem `Bridge.Final.T11`, transported.
-/

namespace YMFlowChallenge

/-- **The root of the Bridge** (`Bridge.T11.Stmt`, `bridge/YMFlowBridge/Assembly.lean`): a construction `Construction N
ε` exists for every `N ≥ 2` and `0 < ε ≤ 1/4`. -/
theorem bridge :
    (∀ N, 2 ≤ N → ∀ ε, 0 < ε → ε ≤ 1/4 → Nonempty (YMFlowChallenge.Construction N ε)) :=
  fun N hN ε h0 h1 => (Bridge.Final.T11 N hN ε h0 h1).map Transport.Construction.ofP

end YMFlowChallenge
