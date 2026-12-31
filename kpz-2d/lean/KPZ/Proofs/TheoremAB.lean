module

public import KPZ.Statements.MainTheorems
import KPZ.Proofs.Closed.TheoremAB

/-!
# Theorems A and B with the same constants: the proof

Theorems A and B. The written-out form of `KPZ.TheoremAB.Stmt`, which is proved in
`KPZ.theoremAB_holds`.
-/

public section

open scoped ENNReal

namespace KPZ.Proofs

/-- **Theorem B**, together with Theorem A and with the same constants, of the combined paper which papers 1 and 2
rewrite. -/
theorem theoremAB :
    ∀ η : Mollifier, ∃ v₀ δ cStar K : ℝ → ℝ,
      ∀ ψ : MatrixBump,
      ∃ (τ c C' : ℝ) (s : ℝ → ℝ≥0∞ → ℝ),
        0 < τ ∧ τ ≤ 1 ∧ 0 < c ∧ c ≤ C' ∧ HasUniformSkewNormalization η ψ τ c C' s ∧
      ∀ a : ℝ, 1 < a →
      ∃ u₀ θ C₀ : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 ≤ C₀ ∧
      ∀ uStar : ℝ, 0 < uStar → uStar ≤ u₀ →
        0 < v₀ uStar ∧ 0 < δ uStar ∧ δ uStar ≤ cStar uStar ∧ cStar uStar < 1 / 2 ∧ 1 ≤ K uStar ∧
        ∃ C : ℝ, 1 ≤ C ∧
          WeakRadiiBounds η a uStar (v₀ uStar) θ C₀ ∧
          GrowthBounds η uStar (v₀ uStar) (δ uStar) (cStar uStar) C ∧
          StrongRadiiBounds η uStar (v₀ uStar) C (K uStar) ∧
          DirectionalRadiiBounds η ψ τ s a uStar (v₀ uStar) θ C₀ :=
  KPZ.theoremAB_holds

end KPZ.Proofs
