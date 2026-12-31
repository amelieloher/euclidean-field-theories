import YMFlow.Proofs.TheoremA
import YMFlow.Paper.Defs.Main
import YMFlow.M456.Statements.Roots
import YMFlow.M2.Proofs.All
import YMFlow.M3.Proofs.All
import YMFlow.M456.Proofs.All
import YMFlowBridge.Proofs.All

/-!
# Theorem A, unconditional

Theorem A of the paper (t.xi, sections/01-results.tex:22-28; `YMFlow.TheoremA`, with no construction in it), proved without
hypotheses: the constructions `Construction N (1/4)` for every `N ≥ 2` come from OpenAI's construction through the Bridge
(`Bridge.Final.T11` at `ε = 1/4`), and the Core's statement `CoreTheoremA` from the joint statement `CoreMain`
(`YMFlow.coreMain_coreTheoremA`), which the roots of M2, M3, M5 and M6 give by `YMFlow.M456.coreMain_of_roots`:
`YMFlow.M2.Final.Root`, `YMFlow.M3.Final.Root`, and the roots of M5 and M6 from their accepted proofs
`YMFlow.M456.Proofs.RootM5.proof`, `YMFlow.M456.Proofs.RootM6.proof` applied to `YMFlow.M456.Final.TheoremD`,
`YMFlow.M456.Final.TheoremE` and the root of M3. The two are joined by `YMFlow.theoremA_of_core`.
This file declares `theoremA` and nothing else.
-/

namespace YMFlowBridge

/-- **Theorem A** (t.xi, sections/01-results.tex:22-28), unconditional. -/
theorem theoremA : YMFlow.TheoremA :=
  YMFlow.theoremA_of_core
    (YMFlow.coreMain_coreTheoremA fun N K =>
      YMFlow.M456.coreMain_of_roots K (YMFlow.M2.Final.Root N _ K) (YMFlow.M3.Final.Root N _ K)
        (YMFlow.M456.Proofs.RootM5.proof N _ K (YMFlow.M456.Final.TheoremD N _ K) (YMFlow.M3.Final.Root N _ K))
        (YMFlow.M456.Proofs.RootM6.proof N _ K (YMFlow.M456.Final.TheoremE N _ K) (YMFlow.M3.Final.Root N _ K)))
    fun N hN => Bridge.Final.T11 N hN _ (one_div_pos.2 four_pos) le_rfl

end YMFlowBridge
