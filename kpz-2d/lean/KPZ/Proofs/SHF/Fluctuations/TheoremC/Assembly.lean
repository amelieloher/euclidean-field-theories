module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.Parts
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartsAB
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartC
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartD
import KPZ.Proofs.SHF.Fluctuations.Removal.OneStep

/-!
# Theorem C of the SHF paper, from its part (e)

Parts (a)–(d) are proved (`partsAB`, `partC`, `partD`); `theoremC_of_partE` assembles
`KPZ.SHF.TheoremC.Stmt` from part (e) (`PartE`, Section 6.3 of the paper, which rests on Lemma 6.2
`KPZ.SHF.DiskMass.Stmt`), choosing the larger of the constants `C` of (a) and (e)
(`PartA2.mono`, `PartA1.mono`, `PartE.mono`).
-/

public section

namespace KPZ.SHF.TheoremCProof

/-- **Theorem C from its part (e).** -/
theorem theoremC_of_partE (hE : ∀ η : Mollifier, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ PartE η C c) :
    TheoremC.Stmt := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hAB⟩ := partsAB
  refine theoremC_of_parts C₁ c₁ hC₁ hc₁ fun η => ?_
  obtain ⟨δ, Ca, hδ, hδ4, hCa, Cpα, hCpα, hA2, hA1, hBT, hBS⟩ := hAB η
  obtain ⟨Ce, ce, hCe, hce, hPE⟩ := hE η
  exact ⟨δ, max Ca Ce, ce, hδ, hδ4, lt_max_of_lt_left hCa, hce,
    fun p => 4 * RemovalChain.oneConst η 1 p, Cpα,
    fun p => mul_pos four_pos (RemovalChain.oneConst_pos η 1 p), hCpα,
    hA2.mono hCa (le_max_left _ _), partD η, hPE.mono hce le_rfl (le_max_right _ _),
    hA1.mono hCa (le_max_left _ _), hBT, hBS, partC η⟩

end KPZ.SHF.TheoremCProof
