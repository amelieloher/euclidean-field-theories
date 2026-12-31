module

public import KPZ.Defs.Growth
import KPZ.Proofs.AssemblyAii
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.DiskProblem
import KPZ.Proofs.Foundations.Law.Size
import KPZ.Proofs.Foundations.Noise.RegularVersion

/-!
# Theorem A(ii): the proof

The deduction
`KPZ.theoremA_ii_of_statements` applied to the proofs of its five hypotheses: the disk problem
(Proposition 5.4), the lower bound (Proposition 9.17), the upper bound (Proposition 9.25), that the
size `A` depends only on the law of the noise, and the regular version of a white noise.
-/

public section

open MeasureTheory ProbabilityTheory

namespace KPZ.Proofs

/-- **Theorem A(ii)** of the combined paper which papers 1 and 2 rewrite (in its form of
20 December 2026; paper 2 states it as `KPZ.Strong.theoremA`). -/
theorem theoremA_ii :
    ∀ η : Mollifier, ∃ u₀ : ℝ, 0 < u₀ ∧
      ∀ uStar : ℝ, 0 < uStar → uStar ≤ u₀ →
        ∃ v₀ : ℝ, 0 < v₀ ∧
          ∃ δ cStar : ℝ, 0 < δ ∧ δ ≤ cStar ∧ cStar < 1 / 2 ∧
            ∃ C : ℝ, 1 ≤ C ∧
              ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
                (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
              ∀ v : ℝ, 0 < v → v ≤ v₀ →
              ∀ S T : ℝ, 2 ≤ S → S ≤ T →
                C⁻¹ * (T / S) ^ δ ≤ growthSize η v uStar P ξ T / growthSize η v uStar P ξ S ∧
                growthSize η v uStar P ξ T / growthSize η v uStar P ξ S ≤ C * (T / S) ^ cStar :=
  KPZ.theoremA_ii_of_statements KPZ.diskProblem KPZ.sizeGrows KPZ.growthUpperBound
    KPZ.Foundations.growthSizeWellDefined KPZ.Foundations.regularVersion

end KPZ.Proofs
