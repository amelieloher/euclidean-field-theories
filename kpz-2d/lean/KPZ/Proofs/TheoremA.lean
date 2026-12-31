module

public import KPZ.Statements.MainTheorems
import KPZ.Proofs.Closed.TheoremA

/-!
# Theorem A: the proof

The written-out form of `KPZ.TheoremA.Stmt`, which is proved in `KPZ.theoremA_holds`.
-/

public section

namespace KPZ.Proofs

/-- **Theorem A** of the combined paper which papers 1 and 2 rewrite (in its form of
20 December 2026). -/
theorem theoremA :
    ∀ η : Mollifier, ∃ v₀ δ cStar K : ℝ → ℝ,
      ∀ a : ℝ, 1 < a →
      ∃ u₀ θ C₀ : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 ≤ C₀ ∧
      ∀ uStar : ℝ, 0 < uStar → uStar ≤ u₀ →
        0 < v₀ uStar ∧ 0 < δ uStar ∧ δ uStar ≤ cStar uStar ∧ cStar uStar < 1 / 2 ∧ 1 ≤ K uStar ∧
        ∃ C : ℝ, 1 ≤ C ∧
          WeakRadiiBounds η a uStar (v₀ uStar) θ C₀ ∧
          GrowthBounds η uStar (v₀ uStar) (δ uStar) (cStar uStar) C ∧
          StrongRadiiBounds η uStar (v₀ uStar) C (K uStar) :=
  KPZ.theoremA_holds

end KPZ.Proofs
