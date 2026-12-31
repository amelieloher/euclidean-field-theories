module

public import YMFlow.Lib.Ward.RV7

/-!
# YMFlow.Lib.Ward.RAG1

Library subject `Ward`: a declaration used by other proofs,
copied here unchanged except for its namespace. Source:

- `YMFlow.M3.Proofs.Compare.Loc1` (`finCell_finePt`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.M3

/-- Up to the translations, the fine lattice has finitely many sites. -/
theorem finCell_finePt {b : ℕ} (hb : 0 < b) : FinCell (finePtSites b) := by
  obtain ⟨E, hE⟩ := finCell_jointSite hb
  refine ⟨E.toRight, fun s => ?_⟩
  obtain ⟨u, e, he, h⟩ := hE (.inr s)
  cases e with
  | inl e => cases h
  | inr e => exact ⟨u, e, Finset.mem_toRight.2 he, Sum.inr_injective h⟩

end YMFlow.Lib.Ward
