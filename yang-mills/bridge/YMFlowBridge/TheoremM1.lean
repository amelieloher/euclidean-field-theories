import YMFlow.Proofs.TheoremM1
import YMFlow.M1.Proofs.All
import YMFlowBridge.Proofs.All
import YMFlow.Proofs.LimitExists

/-!
# Theorem M1, unconditional

Theorem M1 of the working note for M1 (`YMFlow.TheoremM1`, with no construction in it), proved without hypotheses: the constructions
`Construction N ε` for every `N ≥ 2` and `0 < ε ≤ 1/4` come from OpenAI's construction through the Bridge (`Bridge.Final.T11`),
and the Core's statement `CoreTheoremM1` from M1 (`YMFlow.M1.Final.MainM1`, through `YMFlow.MainM1.core_iff`); the two are joined
by `YMFlow.theoremM1_of_core`.

The statement bounds every infinite-volume limit along the multiples of `L₂`; such limits exist for
every `N`, `β` and `L₂` (`YMFlow.exists_isInfiniteVolumeLimit`, `lean/YMFlow/Proofs/LimitExists.lean`,
imported here), so the bound is never vacuous. This file declares `theoremM1` and nothing else; its
purpose is to keep that statement apart from the proofs.
-/

namespace YMFlowBridge

/-- **Theorem M1** (the working note for M1, Section 1), unconditional. -/
theorem theoremM1 : YMFlow.TheoremM1 :=
  YMFlow.theoremM1_of_core (YMFlow.MainM1.core_iff.2 YMFlow.M1.Final.MainM1) Bridge.Final.T11

end YMFlowBridge
