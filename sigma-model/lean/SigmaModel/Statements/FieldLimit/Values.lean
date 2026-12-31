module

public import SigmaModel.Statements.FieldLimit.Weights
public import SigmaModel.Statements.Main

/-! # e.field.split and l.field.values (L7912–L7965, L8181, L8192–L8202) -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal Matrix Matrix.Norms.Frobenius

namespace SigmaModel

/-- e.field.split (L7917–L7921). Partition each parent into its half-open children.
Use `mobMean` and `Bg.CellPoincare.Stmt`. If the parent embeds, its microscopic
average is the mean of the child averages, also across a period seam. -/
def FieldSplitIdentity.Stmt : Prop :=
  ∀ (n L R : ℕ) [NeZero R], 2 ≤ L → ∀ (β r B : ℝ) (S : ℕ → ℝ),
    0 < β → 0 < B → 0 < r → ∀ (i : ℕ), 0 < i → L ^ i ≤ R →
    0 < S i → 0 < S (i - 1) → ∀ (f : E2 → ℝ) (A V : ℝ), IsFieldBV f A V →
    ∀ (v : Lattice → Amb n) (q : Config (Site R R) n),
      let s := (L : ℝ) ^ i / r
      let c := Real.sqrt (β / mobilityScale n β B) * mobAmplitude n β (S (i - 1))
      fieldLevelAverage L β r B S (i - 1) f q - fieldLevelAverage L β r B S i f q =
        c • ∑' z : Lattice, ∑ a : Fin 2 → Fin L,
          let y : Lattice := fun j => (L : ℤ) * z j + (a j : ℕ)
          (fieldWeight (s / L) f y - fieldWeight s f z / (L : ℝ) ^ 2) •
            (mobMean (mobAmplitude n β (S (i - 1)))
              (square (fieldCorner R R (L ^ (i - 1)) y) (L ^ (i - 1))) q - v z)

/-- e.field.split (L7912–L7927). Apply `FieldSplitIdentity.Stmt` with the parent
observation, then `SpinMeanCloseness.Stmt`, `LocChords.Stmt`,
`Bg.CellPoincare.Stmt` and `FieldTransfer.Stmt`.
Start with `RegularSetupExists.Stmt` for the admissible comparison prefix.
The weights have finite support and the site reads are bounded and measurable. -/
def FieldSplit.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ), L₀ ≤ L → IsDyadic L →
    ∀ (a : ℝ), 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ (A : ℝ), 0 < A → ∀ (p : ℝ), 2 ≤ p → ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
    ∀ k : ℕ, fieldLevel L r B ≤ k → (L : ℝ) ^ k ≤ r →
    ∀ (S : ℕ → ℝ), (∀ i ≤ k, IsRemaining n β ((L : ℝ) ^ i) (S i)) →
    let m := r / (L : ℝ) ^ k
    ∀ (f : E2 → ℝ) (V : ℝ), IsFieldBV f (max A (2 * m)) V →
    ∀ i, 1 ≤ i → i ≤ k →
      eLpNorm (fun q => fieldLevelAverage L β r B S (i - 1) f q -
        fieldLevelAverage L β r B S i f q) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (C * (S (i - 1) / S k) ^ (((n : ℝ) - 2)⁻¹ / 2)) *
          min (eLpNorm f 1 volume) (ENNReal.ofReal ((L : ℝ) ^ i / r * V))

/-- l.field.values (L7932, L7947–L7952), comparison with the original spins.
Use `FieldSplit.Stmt` and `MobMeanCloseness.Stmt` together with
`MobDirectionCloseness.Stmt` on the prefix from `RegularSetupExists.Stmt`.
The localised profile has compact support. -/
def FieldValueApprox.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (a : ℝ), 0 < a → ∃ β₀ c₀ : ℝ, 0 < β₀ ∧ 0 < c₀ ∧
    ∀ (c : ℝ), c₀ ≤ c → ∀ (ζ h : E2 → ℝ) (μ : ℝ → ℝ),
      IsFieldCutoff ζ → IsAnchorWeight h → IsMobMollifier μ →
      ∀ (p : ℝ), 2 ≤ p → ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
      ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
      ∀ (S : ℕ → ℝ), (∀ i ≤ fieldLevel L r B, IsRemaining n β ((L : ℝ) ^ i) (S i)) →
      let k := fieldLevel L r B
      let m := fieldSide L r B
      ∀ f : E2 → ℝ, ContDiff ℝ 1 f → fieldJet 1 f < (⊤ : ℝ≥0∞) →
        eLpNorm (fun q => fieldSpinValue β r B (fieldLocalize ζ h m f) q -
          fieldSmooth (L := L) μ c S k m ζ h f q)
          (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (C / m) * fieldJet 1 f

/-- l.field.values (L7935–L7937, L7954–L7958). Subtract the common ancestor
from each direction. Use `CostPathDyadicCount.Stmt`, `MobDirectionCloseness.Stmt`,
`MobDirectionSmooth.Stmt` and `FieldTransfer.Stmt` on the comparison obtained
from `RegularSetupExists.Stmt`.
All sums are finite by `FieldWeights.Stmt`, including for signed tests. -/
def FieldValueAnchor.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (a : ℝ), 0 < a → ∃ β₀ c₀ : ℝ, 0 < β₀ ∧ 0 < c₀ ∧
    ∀ (c : ℝ), c₀ ≤ c → ∀ (ζ h : E2 → ℝ) (ρ : ℝ → ℝ),
      IsFieldCutoff ζ → IsAnchorWeight h → IsMobMollifier ρ →
      ∀ (p : ℝ), 2 ≤ p → ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
      ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
      ∀ (S : ℕ → ℝ), (∀ i ≤ fieldLevel L r B, IsRemaining n β ((L : ℝ) ^ i) (S i)) →
      let k := fieldLevel L r B
      let m := fieldSide L r B
      let e := fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
      let ν := torusLaw β R R n
      (∀ q, ‖e q‖ ≤ 1) ∧
      eLpNorm (fun q => 1 - ‖e q‖ ^ 2) (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (C * Real.log (2 * m) / S k) ∧
      ∀ f : E2 → ℝ, Integrable f → (∫ x, f x) = 0 →
        eLpNorm (fieldSmooth (L := L) ρ c S k m ζ h f) (ENNReal.ofReal p) ν ≤
          ENNReal.ofReal (C * Real.sqrt (Real.log (2 * m))) * eLpNorm f 1 volume

/-- l.field.values (L7933, L7959–L7964). Apply `MobDirectionGram.Stmt` on
disjoint microscopic cell supports, `FieldWeightCovariance.Stmt` for the
deterministic coefficient, and `FieldTransfer.Stmt` with the comparison from
`RegularSetupExists.Stmt`.
Smoothness and finite sums give Borel gradient products. -/
def FieldValueGamma.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (a : ℝ), 0 < a → ∃ β₀ c₀ : ℝ, 0 < β₀ ∧ 0 < c₀ ∧
    ∀ (c : ℝ), c₀ ≤ c → ∀ (ζ h : E2 → ℝ) (ρ : ℝ → ℝ),
      IsFieldCutoff ζ → IsAnchorWeight h → IsMobMollifier ρ →
      ∀ (p : ℝ), 2 ≤ p → ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
      ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
      ∀ (S : ℕ → ℝ), (∀ i ≤ fieldLevel L r B, IsRemaining n β ((L : ℝ) ^ i) (S i)) →
      let k := fieldLevel L r B
      let m := fieldSide L r B
      let e := fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
      let Y := fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
      ∀ f g : E2 → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
        fieldJet 1 f < (⊤ : ℝ≥0∞) → fieldJet 1 g < (⊤ : ℝ≥0∞) →
        eLpNorm (fun q => fieldGamma (pointTime β r) (Y f) (Y g) q -
          (∫ x, f x * g x) • mobProjection (e q)) (ENNReal.ofReal p) (torusLaw β R R n) ≤
          ENNReal.ofReal (C / m ^ 2) * fieldJet 1 f * fieldJet 1 g

/-- x.s1719.field-scale (L7914–L7917), the amplitude coefficient and the
base of the cell telescope. Use `mobAmplitude` and the literal half-open
microscopic cells of `rescaledSite`. Integrability and bounded support
permit the exact finite cell decomposition, including wrapped site reads. -/
def FieldLevelZero.Stmt : Prop :=
  (∀ (n : ℕ), 3 ≤ n → ∀ β B b : ℝ, 0 < β → 0 < B → 0 < b →
    Real.sqrt (β / mobilityScale n β B) * mobAmplitude n β b =
      Real.sqrt b * (b / B) ^ (((n : ℝ) - 2)⁻¹ / 2)) ∧
  ∀ (n L R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ (β r B : ℝ), 0 < β → 0 < r → 0 < B →
    ∀ (S : ℕ → ℝ), S 0 = β → ∀ (f : E2 → ℝ) (A V : ℝ), IsFieldBV f A V →
      ∀ q : Config (Site R R) n, fieldLevelAverage L β r B S 0 f q = fieldSpinValue β r B f q

end SigmaModel
