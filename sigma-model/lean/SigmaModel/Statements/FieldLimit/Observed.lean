module

public import SigmaModel.Defs.FieldLimit.Drift
public import SigmaModel.Statements.Spin.Means
public import SigmaModel.Statements.Spin.Setup

/-! # e.field.observed and p.field.drift (L7981–L7991, L8062–L8081) -/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

/-- e.field.observed (L7981–L7985), the comparison before symmetrization.
Use `SpinMeanSetup.ofRegular` and `SpinMeanLinearComparison.Stmt` on normalized
positive and negative weights, then `MobDirectionCloseness.Stmt` and
`MobMeanCloseness.Stmt`. The field is Borel by `MobDirectionSmooth.Stmt` and
coordinate evaluation. Finite support and `TraceRows.Stmt` give absolute summability. -/
def FieldObservedAverage.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ c₀ > (0 : ℝ), ∀ c ≥ c₀, ∀ (ρ : ℝ → ℝ), IsMobMollifier ρ →
    ∀ (p : ℝ), 2 ≤ p → ∃ C₀ P₀ : ℝ, 0 < C₀ ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C O ε →
    ∀ (k t : ℕ) [NeZero t], k ≤ s.N → B₀ ≤ B k →
    let T := towerSide L t k
    let X := rectChain T T
    X.IsAdmitted K.grid s A k → LocMargin L s.N k (T 0) (T 0) (B k) Pper →
    ∀ (o : Lattice) (w : Lattice →₀ ℝ),
      Set.InjOn (fun z => (X.per k).proj (o + z)) w.support →
      let V := X.fieldObserved ⟨k, Nat.lt_succ_self k⟩ o
      let μ := X.locHistoryLaw (n := n) K.grid b β k
      let y := fun q : X.LocHistory k n => ∑ z ∈ w.support,
        w z • mobDirection (L := L) ρ c B k
          (ambient (mobCellSpins (s := L ^ k) (fieldCorner (T 0) (T 0) (L ^ k) (o + z)) (q 0)))
      eLpNorm (fun q => Real.sqrt (B k) • (y q -
        ∑ z ∈ w.support, w z • ∑' v, fieldAveragePred K.grid C L k v • V q (z + v)))
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
          (C₀ * (Real.sqrt (∑ z ∈ w.support, w z ^ 2) +
            (Real.sqrt (B k))⁻¹ * ∑ z ∈ w.support, |w z|))

/-- e.field.observed (L7986–L7991). Pair opposite offsets of the mass-one
prediction kernel. Use `FieldObservedAverage.Stmt` for the separate averaging
error, `LocChords.Stmt` for the last hypothesis, and `FieldWeights.Stmt` for
the weight differences. Absolute summability follows from the second moment
of the kernel, finite support of the weights and bounded observed spins. -/
def FieldObservedSymmetry.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (p b A D : ℝ), 1 ≤ p → 0 < b → 0 ≤ A → 0 ≤ D →
    ∀ (K : Lattice → ℝ) (w : Lattice →₀ ℝ) (V : Ω → Lattice → Amb n),
      Summable (fun v => |K v| * (1 + Bg.latticeRadius v) ^ 2) →
      (∑' v, K v) = 1 → Function.Even K →
      (∀ z, Measurable (fun q => V q z)) → (∀ q z, ‖V q z‖ ≤ 1) →
      (∀ v, (∑' z, |w z - w (z + v)|) ≤ A * Bg.latticeRadius v) →
      (∀ z v, eLpNorm (fun q => V q (z + v) - V q z) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (D * Bg.latticeRadius v / Real.sqrt b)) →
      let E := fun q => Real.sqrt b • ∑ z ∈ w.support,
        w z • ((∑' v, K v • V q (z + v)) - V q z)
      (∀ q, E q = (Real.sqrt b / 2) • ∑' v, ∑' z,
        (K v * (w z - w (z + v))) • (V q (z + v) - V q z)) ∧
      eLpNorm E (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (A * D / 2 * ∑' v, |K v| * Bg.latticeRadius v ^ 2)

/-- p.field.drift (L8062–L8076), move the positive kinetic operator onto the
localized weights before wrapping. `FreeStep.Stmt` supplies the two moments
of the symbol. The fifth absolute moment controls the translated fourth derivatives.
`FieldLocalization.Stmt` and the jet bound give integrability of the profiles. -/
def FieldKineticWeight.Stmt : Prop :=
  ∀ (ζ h : E2 → ℝ), IsFieldCutoff ζ → IsAnchorWeight h →
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℝ), 1 ≤ m →
    ∀ (K : Lattice → ℝ), Summable (fun v => |K v| * (1 + Bg.latticeRadius v) ^ 5) →
      Function.Even K → (∑' v, K v) = 0 →
      (∀ i j : Fin 2, (∑' v, K v * (v i : ℝ) * (v j : ℝ)) = if i = j then -2 else 0) →
      ∀ f : E2 → ℝ, ContDiff ℝ 4 f → fieldJet 4 f < (⊤ : ℝ≥0∞) →
        let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
        let d := fun z => m ^ 2 * (∑' v, K v * w (z + v)) -
          fieldWeight m⁻¹ (fieldLocalize ζ h m (fieldLap f)) z
        Summable (fun z => (1 + Bg.latticeRadius z / m) * |d z|) ∧
        (∑' z, d z) = 0 ∧
        (∑' z, (1 + Bg.latticeRadius z / m) * |d z|) ≤
          C * (1 + ∑' v, |K v| * (1 + Bg.latticeRadius v) ^ 5) *
            (fieldJet 4 f).toReal / m ^ 2

/-- e.field.observed (L7986–L7991), the averaged prediction is even and has
mass one and a uniform weighted absolute second moment. Apply
`Prediction.Stmt` and `TraceRows.Stmt` with the ancestor of each
descendant equal to the origin. Reflection is the square of the quarter turn
about the cell centre. -/
def FieldAveragePred.Stmt : Prop :=
  ∀ (φ : ℝ → ℝ), IsBump φ → ∀ (F : FormClass) (A : ℕ → ℝ),
    ∃ L₀ : ℕ, ∀ (L : ℕ), 2 ≤ L → L₀ ≤ L →
    let g := fun _ : ℕ => ordinaryGrid φ L
    (g 0).IsRegular A →
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ),
      (∀ i, IsForm F (κ i)) → IsFreeTower g κ Cf → ∀ k : ℕ,
      let P := fieldAveragePred g Cf L k
      Function.Even P ∧ HasSum P 1 ∧
        Summable (fun v => |P v| * (1 + Bg.latticeRadius v) ^ 2) ∧
        (∑' v, |P v| * (1 + Bg.latticeRadius v) ^ 2) ≤ C

end SigmaModel
