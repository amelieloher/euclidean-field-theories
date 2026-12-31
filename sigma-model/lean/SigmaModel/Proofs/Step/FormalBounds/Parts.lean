module

public import SigmaModel.Proofs.Step.FormalBounds.ReplacementBounds
public import SigmaModel.Statements.Step.FormalBoundsAssembly

/-!
# FormalBoundsParts (L1943, L1962–L1963, L2050–L2060)
-/

public section

namespace SigmaModel

open FormalBoundsEstimates

theorem FormalBoundsParts.proof : FormalBoundsParts.Stmt := by
  intro n ℓ c₀ c B σ hc hσ
  by_cases hl : 0 < ℓ
  · by_cases hB : 0 ≤ B
    · let p : BoundParams := ⟨n, ℓ, c₀, c, B, σ⟩
      obtain ⟨a, K, ha, hK, h⟩ := uniform_all_bounds (p := p) hc hl hB hσ
      refine ⟨a, K, ha, hK, ?_⟩
      intro g sym hg hℓ hsym G G' _ _ T T' hT O A hO hA
      let d : BoundData p := {
        X := G
        X' := G'
        groupX := inferInstance
        groupX' := inferInstance
        I := ⟨n, g, T, T', O, c₀, sym, A⟩
        lawful := hg
        side_eq := hℓ
        coarse := hT
        n_eq := rfl
        c₀_eq := rfl
        nonempty := hsym
        small := hO
        box := hA }
      exact h d
    · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
      intro g sym hg hℓ hsym G G' _ _ T T' hT O A hO hA
      exfalso
      exact hB ((tsum_nonneg fun _ => by positivity).trans (hO.cov.1 0).2)
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro g sym hg hℓ hsym G G' _ _ T T' hT O A hO hA
    exact (hl (hℓ ▸ hg.side_pos)).elim

end SigmaModel
