module

public import SigmaModel.Defs.Cost.Testing
public import SigmaModel.Statements.Cost.FibreEnergy
public import SigmaModel.Statements.FormCalc.Subdivision
public import SigmaModel.Statements.Lift.History

/-!
# l.cost.labels/i–ii (L4799–L4916)

The proof first handles copies. Inputs are `FormCalc.CostSub.Stmt` and `Bg.FibreMeasurable.Stmt`
for L4814–L4824, `FormCalc.CutoffFamily.Stmt` and `FormCalc.HodgeRestrict.Stmt` for L4827–L4840, and `FormCalc.TwoRotations.Stmt` for L4842–L4865. Resampling and the conditional average
use the same `TorusChain.liftHat` as Lift. Coefficients have finite moments explicitly.
`FormCalc.IsExteriorWeight` includes the bounded measurable weights used for duality at L4926.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc

/-- One label for a copy, L4814–L4824 and L4876–L4915.
In the graph at speed r/√β, gradients are admissible with derivative zero.
The Lift history interface also applies to the generic history in `PointProjectCopy.Stmt`. -/
def CostLabelOneCopy.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (Ag : ℕ → ℝ) (Fclass : FormClass), IsBump φ →
  ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), LocRegularRules K φ L Ag A σpoly →
  ∀ P D H M₀ p p₀ : ℝ, 0 < A → 1000 ≤ P → 2 ≤ H → 0 < M₀ → 2 ≤ p → 1 ≤ p₀ →
  ∀ m : ℝ, 1 < m → m < p → ∃ q₀ : ℝ, 2 ≤ q₀ ∧
  ∀ q ≥ q₀, ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
  ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
    (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    (∀ i, IsForm Fclass (κ i)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
    let X := rectChain t t
    ∀ (j m₀ k : ℕ), k ≤ m₀ → Bmin ≤ B j →
    LiftRegularHistory (L := L) K H P D A M₀ β Pper s b B Y t t J m₀ →
    LocMarginAt L s.N m₀ j (t 0) (t 0) (B m₀) Pper →
    IsCostPast n L β p₀ p B j →
    ∀ (a : Site (t 0) (t 0)) (r : ℝ), (L : ℝ) ^ k ≤ r →
    let Q := square a (L ^ j)
    let w := 10 * L ^ k
    let innerSquare := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let ν := torusLaw β (t 0) (t 0) n
    let Λ := LiftLabel (X.Grp (0 + k)) n
    let h := X.liftCopy K.grid 0 k
    ∀ v, IsExteriorWeight ν Q m v →
    ∀ (F : Λ → X.LocHistory J n → ℝ),
      (∀ α, X.IsLocFuture k (F α) ∧ MemLp (F α) (ENNReal.ofReal q) μ) →
      (∀ α ω, F α ω ≠ 0 → X.liftResamplingSites K.grid k {α.1} ⊆ innerSquare) →
    ∀ (V : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 1 → ℝ)
      (dV : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 2 → ℝ),
      Measurable V → Measurable dV →
      (∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η) ∧
        IsClass (boxCls β Q dV η) (boxArr Q dV η) ∧
        WithLp.toLp 2 (boxCls β Q V η, boxCls β Q dV η) ∈
          extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1) →
      costOneTestNorm β Q V dV ≤ 1 →
      let U := fun η I => X.liftHat K.grid b
        (fun ω => costOneAction h (fun α => F α ω) (ω 0) I) η
      |costBoxPairing β Q v U V| ≤
        C * (L : ℝ) ^ k * Real.sqrt (B k / β) * Bg.MixedNorm.squareNorm μ q F

/-- Two labels for a copy, L4827–L4915. A joint-form test of energy at most one
replaces the spectral test. The pair norm includes one half in its square.
`CostFibreEnergyMeasurable.Stmt` covers the exterior test energy.
Use `CostLevelPartition.Stmt` and `CostLevelCount.Stmt` for L4867–L4876 and L4911.
The remaining power Cstar is fixed by `CostHigherMoment.Stmt` before m.
`RegularSetup.liftRegularHistory` supplies the history for the resampling. -/
def CostLabelTwoCopy.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (Fclass : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ p p₀ : ℝ, 2 ≤ p → 1 ≤ p₀ →
  ∀ Cstar : ℝ, 0 ≤ Cstar →
  ∀ m : ℝ, 1 < m → m < p → ∃ q₀ : ℝ, 2 ≤ q₀ ∧
  ∀ q ≥ q₀, ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
  ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag Fclass cg cs Cst A σpoly β M₀ b B Y κ Cfree O ε →
    ∀ (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    let X := rectChain t t
    ∀ (j m₀ k : ℕ), k ≤ m₀ → Bmin ≤ B j →
    X.IsAdmitted K.grid s A J → 3 ≤ t 0 → m₀ < J →
    (∃ i, J ≤ i ∧ LocMarginAt L s.N m₀ i (t 0) (t 0) (B m₀) Pper) →
    LocMarginAt L s.N m₀ j (t 0) (t 0) (B m₀) Pper →
    IsCostPast n L β p₀ p B j →
    (∀ l ≤ m₀, ∀ (R : ℕ) [NeZero R], 3 ≤ R → L ^ l ∣ R → ∀ a : Site R R,
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ l * B l ^ (-p₀)) a (L ^ l))
        (⌈4 * p⌉₊ : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (B l ^ Cstar * (B l / β))) →
    ∀ (a : Site (t 0) (t 0)) (r : ℝ), (L : ℝ) ^ k ≤ r →
    let Q := square a (L ^ j)
    let w := 10 * L ^ k
    let innerSquare := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let ν := torusLaw β (t 0) (t 0) n
    let Λ := LiftLabel (X.Grp (0 + k)) n
    let h := X.liftCopy K.grid 0 k
    ∀ v, IsExteriorWeight ν Q m v →
    ∀ (F : Λ → Λ → X.LocHistory J n → ℝ),
      (∀ α α' ω, F α α' ω = -F α' α ω) →
      (∀ α α', X.IsLocFuture k (F α α') ∧ MemLp (F α α') (ENNReal.ofReal q) μ) →
      (∀ α α' ω, F α α' ω ≠ 0 →
        X.liftResamplingSites K.grid k {α.1, α'.1} ⊆ innerSquare) →
    ∀ (V : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 2 → ℝ),
      Measurable V →
      (∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η)) →
      (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt β) (boxCls β Q V η) ∂ν) ≤ 1 →
      let U := fun η I => X.liftHat K.grid b
        (fun ω => costTwoAction h (Matrix.of fun α α' => F α α' ω) (ω 0) I) η
      |costBoxPairing β Q v U V| ≤
        C * ((L : ℝ) ^ k) ^ 2 * (B k / β) * B k ^ Cstar * pairNorm μ q F

end SigmaModel

