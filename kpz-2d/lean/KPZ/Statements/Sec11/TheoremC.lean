module

public import KPZ.Statements.Sec11.Invariant

/-! # Theorem C and its slope extension -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

/-- The physical exit-scale family in the introduction, expressed in the enclosing two-sided
window (Section 3.2, Section 10.1). The exit-scale cutoff is `ε/R_e` and
the upper bound on the strength is chosen before the sequence. -/
def IsExitStrongLimit (η : Mollifier) (uStar v₀ Cw : ℝ) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) : Prop :=
  ∃ S : ℕ → StationaryScale η Cw, StrongLimitAlong P Z S ∧
    ∀ n, (S n).d = exitCutoff η (S n).v uStar ∧ (S n).v ≤ v₀

/-- **Theorem C.** In every strong limit, almost surely
every continuous initial height of sublinear growth is attracted on every compact set,
with exact agreement of increments after a finite starting lag. For each compact set,
uniform positive constants `C,c` give probability at least `1-CS^-c` of simultaneous
agreement for every `T ≥ S ≥ 1` and every initial height with growth
`|f(x)-f(0)| ≤ T^(1/50)(1+|x|)^(9/10)`. The law of `h₀` is the only normalized sublinear
invariant law. The law of `𝓛` determines the joint law.

The physical exit-scale data use `exitCutoff`; `Cw` is a uniform enclosing window.
Every witnessing equation supplies a stationary measure with `IsStationaryLaw`;
`StationaryLaw` gives its existence and uniqueness.
Constants for the probability bound depend on the compact set and the standing parameters,
and are fixed before the strong limit. The event is measurable in the completion and carries
both time-domain validity and attainment. The law determination is stated across arbitrary
probability spaces for the fixed physical parameters. -/
def strong_limit_uniqueness.Stmt : Prop :=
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
        P.map (fun ω => (Z ω).1) = P'.map (fun ω => (Z' ω).1) → P.map Z = P'.map Z'

/-- **Corollary 11.17.** The shear `𝓛^e` has the
law of `𝓛`. Its flat-start limit exists almost surely simultaneously at every point.
Undoing the shear yields `h^e`, which satisfies the attained height composition law.
The almost sure attraction and the unique invariant law conclusions of Theorem C hold
for initial data with `f(x)-e·x=o(|x|)`.

The flat-start limit of the sheared field is a measurable random continuous height; this is
the common reconstruction in Lemma 11.16. -/
def strong_limit_attracts_every_slope.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z → ∀ e : Plane,
      P.map (fun ω => shearLandscape e (Z ω).1) = P.map (fun ω => (Z ω).1) ∧
      ∃ hShear : Ω → LimitHeight, Measurable hShear ∧
        (∀ᵐ ω ∂P, IsFlatLimit (shearLandscape e (Z ω).1) (hShear ω)) ∧
        (∀ᵐ ω ∂P, (∀ (s t : ℝ) (hst : s < t),
          HasHeightUpdateAt (Z ω).1 (slopeHeight e (hShear ω)) s t hst) ∧
          AttractsSublinearPerturbations (Z ω).1 (slopeHeight e (hShear ω)) e) ∧
        let admissible : Height → Prop := fun f => IsSublinear (f - linearHeight e)
        let μ := P.map (fun ω => limitHeightSlice (slopeHeight e (hShear ω)) 0)
        IsLimitInvariantLaw (limitUnitLaw P Z) admissible μ ∧
        ∀ ν, IsLimitInvariantLaw (limitUnitLaw P Z) admissible ν → ν = μ

end KPZ
