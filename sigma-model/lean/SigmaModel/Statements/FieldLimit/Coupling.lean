module

public import SigmaModel.Defs.FieldLimit.Samples
public import SigmaModel.Statements.FieldLimit.Strong
public import SigmaModel.Statements.Field.Anchor
public import SigmaModel.Statements.Field.Past
public import SigmaModel.Statements.Field.Reverse
public import SigmaModel.Statements.Bg.Paths.GaussCompletion

/-! # l.field.coupling and u.s1719.fdd (L8170–L8237) -/

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace SigmaModel

/-- l.field.coupling (L8181–L8185), retain a direction at the start of a shifted
nonnegative window. `FieldAnchorUniform.Stmt`, `FieldValueAnchor.Stmt`,
`FieldValueApprox.Stmt` and `FieldReverse.Stmt` supply the estimates.
All evaluations are measurable under `IsLangevin.measurable`. -/
def FieldCouplingDirection.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ a : ℝ, 0 < a → ∃ β₀ c₀ : ℝ, 0 < β₀ ∧ 0 < c₀ ∧
    ∀ c ≥ c₀, ∀ (ρ : ℝ → ℝ) (ζ h : E2 → ℝ),
      IsMobMollifier ρ → IsFieldCutoff ζ → IsAnchorWeight h →
    ∀ T : ℝ, 0 < T → ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
    ∀ (S : ℕ → ℝ), (∀ i ≤ fieldLevel L r B, IsRemaining n β ((L : ℝ) ^ i) (S i)) →
    let k := fieldLevel L r B
    let m := fieldSide L r B
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
    ∀ s : ℝ, 1 ≤ s → s ≤ m ^ (1 / 32 : ℝ) →
      let E := fun o => anchorDir β r B h (fun u => q u o)
      let E₀ := fun o => anchorDir β r B h (fun u => q (u + (s * pointTime β r).toNNReal) o)
      let e := fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
      P.map E = (sphUnif n).map Subtype.val ∧
      eLpNorm (E₀ - E) 2 P ≤ ENNReal.ofReal (C / m) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) (s + T),
        eLpNorm (fun o => e (q ((u * pointTime β r).toNNReal) o) - E o) 2 P ≤
          ENNReal.ofReal (C / m)

/-- l.field.coupling (L8192–L8203), the per-test endpoint error in the martingale
decomposition. Use `FieldPast.Stmt`, `Bg.PlaneHeatDerivatives.Stmt`,
`FieldValueAnchor.Stmt`, `FieldValueApprox.Stmt` and `FieldStrong.Stmt`.
Each scalar term represents a measurable L² variable. -/
def FieldCouplingEndpointCost.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n J : ℕ) (m S K C₀ : ℝ), 1 ≤ m → 1 ≤ S → 0 ≤ K → 0 ≤ C₀ →
    ∀ (spin start drift endpoint mart : Fin J → Ω → Amb n),
      (∀ i, MemLp (start i) 2 P ∧ MemLp (drift i) 2 P ∧ MemLp (endpoint i) 2 P) →
      (∀ i, spin i - mart i =ᵐ[P] start i + drift i + endpoint i) →
      (∀ i, eLpNorm (start i) 2 P ≤ ENNReal.ofReal
        (C₀ * K * (Real.sqrt (Real.log (2 * m) / S) + S ^ 4 / m))) →
      (∀ i, eLpNorm (drift i) 2 P ≤ ENNReal.ofReal (C₀ * K * S ^ 5 / m)) →
      (∀ i, eLpNorm (endpoint i) 2 P ≤ ENNReal.ofReal (C₀ * K / m)) →
      eLpNorm (fun o => (WithLp.toLp 2 (fun ij : Fin J × Fin n =>
        (spin ij.1 o - mart ij.1 o) ij.2) : EuclideanSpace ℝ (Fin J × Fin n))) 2 P ≤
        ENNReal.ofReal (3 * Real.sqrt J * C₀ * K *
          (Real.sqrt (Real.log (2 * m) / S) + S ^ 5 / m))

/-- l.field.coupling (L8205–L8223), bracket perturbation by a change of direction.
Use `FieldStrongBracket.Stmt` for the first error and `FieldCouplingDirection.Stmt`
for the second. Integrability follows from the given finite errors and the
bounded projections. The matrix norm is the Hilbert–Schmidt norm. -/
def FieldCouplingBracket.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (v E : Ω → Amb n), Measurable v → Measurable E →
    (∀ᵐ q ∂μ, ‖v q‖ ≤ 1 ∧ ‖E q‖ = 1) →
    ∀ (Γ : Ω → Matrix (Fin n) (Fin n) ℝ) (I A B : ℝ),
      Measurable Γ → 0 ≤ A → 0 ≤ B →
      eLpNorm (fun q => Bg.completionHS (Γ q - (2 * I) • mobProjection (v q))) 1 μ ≤
        ENNReal.ofReal A →
      eLpNorm (v - E) 2 μ ≤ ENNReal.ofReal B →
      eLpNorm (fun q => Bg.completionHS (Γ q - (2 * I) • mobProjection (E q))) 1 μ ≤
        ENNReal.ofReal (A + 4 * Real.sqrt n * |I| * B)

/-- l.field.coupling (L8170–L8176, L8178–L8237).
Use `FieldCouplingDirection.Stmt`, `FieldGraphTimeApprox.Stmt`,
`FieldMeshTerminal.Stmt`, `FieldMeshCovariance.Stmt`, `FieldCouplingEndpointCost.Stmt`,
`FieldCouplingBracket.Stmt`, `Bg.GaussCompletion.Stmt` and `FieldLimitLaw.Stmt`.
Use `fieldTargetBracket` for the completed Gaussian bracket.
Take a mesh on the shifted nonnegative time window. The centre of each mesh
increment is its conditional expectation from the Markov law. At the finite
set of release times split both the drift integrals and the target covariance.
`FieldPast.Stmt` makes the Gaussian samples measurable and adds the early tail.
Spin sample measurability follows from the finite site weights. -/
def FieldCoupling.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ L : ℕ, 4 ≤ L ∧ IsDyadic L ∧
    ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ (h : E2 → ℝ), IsAnchorWeight h → ∀ T A : ℝ, 0 < T → 0 < A →
    ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (E : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W →
    let m := fieldSide L r B
    ∀ (J : ℕ) (K S : ℝ) (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ),
      IsFieldProfiles A K f → (∀ i, τ i ∈ Set.Icc (0 : ℝ) T) → 1 ≤ S → S ≤ m ^ (1 / 32 : ℝ) →
      CoupledWithin (P.map fun o => (anchorDir β r B h (fun u => q u o),
        fieldSpinSamples β r B h f τ (fun u => q u o)))
        (P'.map fun o => (E o, fieldLimitSamples E W h f τ o)) (C * fieldCouplingCost m S K J)

/-- u.s1719.fdd (L8170–L8176, L8308–L8309), joint finite-dimensional
laws against bounded continuous tests. Use `FieldCoupling.Stmt` with a growing
window and the small-cost test estimate of Field. Both marginals are measurable
by `FieldPast.Stmt`, `IsLangevin.measurable` and finite site sums. -/
def FieldFDD.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ (h : E2 → ℝ), IsAnchorWeight h → ∀ T A : ℝ, 0 < T → 0 < A →
    ∀ (J : ℕ) (K : ℝ) (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ),
      IsFieldProfiles A K f → (∀ i, τ i ∈ Set.Icc (0 : ℝ) T) →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (E : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W →
    ∀ (G : BoundedContinuousFunction (Amb n × EuclideanSpace ℝ (Fin J × Fin n)) ℝ),
      ∀ η : ℝ, 0 < η → ∃ M : ℝ, 1 ≤ M ∧
      ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
        |(∫ o, G (anchorDir β r B h (fun u => q u o),
          fieldSpinSamples β r B h f τ (fun u => q u o)) ∂P) -
          (∫ o, G (E o, fieldLimitSamples E W h f τ o) ∂P')| ≤ η

end SigmaModel
