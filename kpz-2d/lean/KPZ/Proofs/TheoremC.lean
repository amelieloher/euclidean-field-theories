module

public import KPZ.Statements.Sec11.TheoremC
import KPZ.Proofs.Closed.StrongLimitUniquenessHolds

/-!
# Theorem C: the proof

The written-out form of `KPZ.strong_limit_uniqueness.Stmt`, which is
proved in `KPZ.strong_limit_uniqueness_holds`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Proofs

/-- **Theorem C** of the combined paper which papers 1 and 2 rewrite, for the strong limits at the exit radius (its
statement in paper 2 is `KPZ.Strong.theoremC`). -/
theorem theoremC :
    ∀ η : Mollifier, ∃ u₀ : ℝ, 0 < u₀ ∧
    ∀ uStar : ℝ, 0 < uStar → uStar ≤ u₀ →
      ∃ v₀ Cw : ℝ, 0 < v₀ ∧ 1 ≤ Cw ∧
        (∀ v : ℝ, 0 < v → v ≤ v₀ → TwoSidedWindow Cw (exitCutoff η v uStar) v) ∧
        (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Z : Ω → Landscape × LimitHeight), IsExitStrongLimit η uStar v₀ Cw P Z →
          ∀ᵐ ω ∂P, AttractsSublinearPerturbations (Z ω).1 (Z ω).2 0) ∧
        (∀ E : Set (ℝ × Plane), IsCompact E → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
          ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (Z : Ω → Landscape × LimitHeight), IsExitStrongLimit η uStar v₀ Cw P Z →
            ∀ S ≥ (1 : ℝ), ∃ A : Set Ω, NullMeasurableSet A P ∧
              P Aᶜ ≤ ENNReal.ofReal (C * S ^ (-c)) ∧
              ∀ ω ∈ A, ∀ T ≥ S, ∀ f : Height, HasAttractionGrowth T f →
                AttractsOn (Z ω).1 (Z ω).2 E T f) ∧
        (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Z : Ω → Landscape × LimitHeight), IsExitStrongLimit η uStar v₀ Cw P Z →
          let μ := P.map (fun ω => limitHeightSlice (Z ω).2 0)
          IsLimitInvariantLaw (limitUnitLaw P Z) IsSublinear μ ∧
          ∀ ν, IsLimitInvariantLaw (limitUnitLaw P Z) IsSublinear ν → ν = μ) ∧
        ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
          (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
          (Z : Ω → Landscape × LimitHeight) (Z' : Ω' → Landscape × LimitHeight),
          IsExitStrongLimit η uStar v₀ Cw P Z → IsExitStrongLimit η uStar v₀ Cw P' Z' →
          P.map (fun ω => (Z ω).1) = P'.map (fun ω => (Z' ω).1) → P.map Z = P'.map Z' :=
  KPZ.strong_limit_uniqueness_holds

end KPZ.Proofs
