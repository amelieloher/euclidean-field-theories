module

public import KPZ.Statements.Sec11.Limit

/-! # Strong-limit compactness, composition, independence and invariances -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ

/-- **Theorem 11.1 (fixed times).**
Every sequence as in (3.6) has a subsequential strong limit. The limit obeys the two attained
maximisation identities at fixed times, has independent restrictions to intervals with disjoint
interiors and independent future restriction and present shape, and is invariant under translated
and reanchored space-time shifts and under gain shears.

Part (i) is split into this fixed-times statement and a simultaneous all-times statement.
Each fixed triple or pair has one full-measure event for all spatial endpoints, which also
gives (i) on any specified countable set of times. Independence is joint for finite families.
Gain invariance is given via the equivalent shear of `𝓛`. In Step 4 of the proof of Theorem 11.1
the shifted primitive is recentered at its new zero. The normalisation follows from the
prelimit. -/
def strong_limit_exists_and_fixed_time_properties.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
    (∀ S : ℕ → StationaryScale η Cw, IsJointScaling η (fun n => (S n).toKernelScale) →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧
        ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (Z : Ω → Landscape × LimitHeight), StrongLimitAlong P Z (S ∘ φ)) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
      (∀ᵐ ω ∂P, (Z ω).2 (0, 0) = 0) ∧
      (∀ (s u t : ℝ) (hsu : s < u) (hut : u < t),
        ∀ᵐ ω ∂P, HasMaxCompositionAt (Z ω).1 s u t hsu hut) ∧
      (∀ (s t : ℝ) (hst : s < t),
        ∀ᵐ ω ∂P, HasHeightUpdateAt (Z ω).1 (Z ω).2 s t hst) ∧
      (∀ (n : ℕ) (I : Fin n → Set ℝ), (∀ i, OrdConnected (I i)) →
        Pairwise (fun i j => Disjoint (interior (I i)) (interior (I j))) →
        iIndep (fun i => landscapeSigma (fun ω => (Z ω).1) (I i)) P) ∧
      (∀ s : ℝ, Indep (landscapeSigma (fun ω => (Z ω).1) (Ici s))
        (MeasurableSpace.comap (fun ω => limitShape (Z ω).2 s) inferInstance) P) ∧
      (∀ (a : ℝ) (b : Plane), P.map (fun ω => translateLimit a b (Z ω)) = P.map Z) ∧
      ∀ e : Plane, P.map (fun ω => shearLandscape e (Z ω).1) = P.map (fun ω => (Z ω).1)

/-- **Theorem 11.1 (all times).** Both identities
(3.8) hold on one full-measure event, for all ordered times and positions, with both
maxima attained. Same carriers as the fixed-times part, with time quantifiers inside a.e. -/
def strong_limit_max_composition_all_times.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
    ∀ᵐ ω ∂P,
      (∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt (Z ω).1 s u t hsu hut) ∧
      ∀ (s t : ℝ) (hst : s < t), HasHeightUpdateAt (Z ω).1 (Z ω).2 s t hst

end KPZ
