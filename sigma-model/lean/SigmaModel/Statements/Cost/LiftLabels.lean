module

public import SigmaModel.Defs.Pin.Primitive
public import SigmaModel.Statements.Cost.Labels
public import SigmaModel.Statements.Lift.Product

/-! l.cost.labels/i–ii, L4799–L4809 and L4814–L4916. The lift is estimated by adding
ordinary copies of its successive differences (L4915). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc

/-- l.cost.labels/i, L4799–L4809 and L4814–L4824, L4876–L4915, for the lift.
The initial collar ensures that all intermediate lift labels and copies have room
for the exterior resampling. Its constant and the estimate precede the inverse order.
Inputs: `CostLabelOneCopy.Stmt`, `LiftGradient.Stmt`, `LiftProducts.Stmt`,
`LiftCopyNorms.Stmt`, `LiftCopySupport.Stmt`, `LiftOneRange.Stmt`,
`CostLabelPairingSum.Stmt` and `CostLabelLiftSeries.Stmt`.
The finite products preserve the displayed moments, and `LiftHistory.Stmt` takes the hat
in `TorusChain.pinHatOne`. The Lift history interface also applies to
`PointProjectLifted.Stmt`. -/
def CostLabelOneLift.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (Ag : ℕ → ℝ) (Fclass : FormClass), IsBump φ →
  ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), LocRegularRules K φ L Ag A σpoly →
  ∀ (d : ℕ → ℕ) (c₀ C₀ : ℝ), (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < c₀ → c₀ ≤ C₀ →
  ∀ P D H M₀ p p₀ : ℝ, 0 < A → 1000 ≤ P → 2 ≤ H → 0 < M₀ → 2 ≤ p → 1 ≤ p₀ →
  ∀ m : ℝ, 1 < m → m < p → ∃ q₀ : ℝ, 2 ≤ q₀ ∧
  ∀ q ≥ q₀, ∃ C Csupp : ℝ, 0 ≤ C ∧ 1 ≤ Csupp ∧ ∀ (Jorder : ℕ) (Cjet : ℕ → ℝ),
  ∃ Pmin : ℝ, 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
  ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
    (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    (∀ i, IsForm Fclass (κ i)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
    let X := rectChain t t
    ∀ (j m₀ k : ℕ), k ≤ m₀ → Bmin ≤ B j →
    LiftRegularHistory (L := L) K H P D A M₀ β Pper s b B Y t t J m₀ →
    LocMarginAt L s.N m₀ j (t 0) (t 0) (B m₀) Pper →
    IsCostPast n L β p₀ p B j →
    ∀ U : ℕ → LiftStepData n L,
    LiftProductFamily U K φ Ag Fclass σpoly A d c₀ C₀ Jorder m₀ Cjet b κ Cfree →
    ∀ (a : Site (t 0) (t 0)) (r : ℝ), (L : ℝ) ^ k ≤ r →
    let Q := square a (L ^ j)
    let w := ⌈Csupp * (L : ℝ) ^ k * (1 + Real.log (B k)) ^ 18⌉₊
    let innerSquare := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let ν := torusLaw β (t 0) (t 0) n
    let Λ := LiftLabel (X.Grp k) n
    ∀ v, IsExteriorWeight ν Q m v →
    ∀ (F : Λ → X.LocHistory J n → ℝ),
      (∀ α, X.IsLocFuture k (F α) ∧ MemLp (F α) (ENNReal.ofReal q) μ) →
      (∀ α st, F α st ≠ 0 →
        X.pinDescendants K.grid k {α.1} ⊆ (innerSquare : Set (Site (t 0) (t 0)))) →
    ∀ (V : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 1 → ℝ)
      (dV : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 2 → ℝ),
      Measurable V → Measurable dV →
      (∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η) ∧
        IsClass (boxCls β Q dV η) (boxArr Q dV η) ∧
        WithLp.toLp 2 (boxCls β Q V η, boxCls β Q dV η) ∈
          extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1) →
      costOneTestNorm β Q V dV ≤ 1 →
      let W := X.pinHatOne U K.grid b k (fun st α => F α st)
      |costBoxPairing β Q v W V| ≤
        C * (L : ℝ) ^ k * Real.sqrt (B k / β) * Bg.MixedNorm.squareNorm μ q F

/-- l.cost.labels/ii, L4799–L4809 and L4827–L4915, for the alternating lift.
Use `CostLabelTwoCopy.Stmt`, `LiftGradient.Stmt`, `LiftCopyNorms.Stmt`,
`LiftCopySupport.Stmt`, `LiftOneRange.Stmt` and `CostLabelLiftSeries.Stmt`.
The joint test energy is measurable by `CostFibreEnergyMeasurable.Stmt`.
`TorusChain.pinHatTwo` is the same ordered-pair action used by the primitive.
`RegularSetup.liftRegularHistory` supplies the history for the copy estimates. -/
def CostLabelTwoLift.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (Fclass : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ (d : ℕ → ℕ) (c₀ C₀ : ℝ), (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < c₀ → c₀ ≤ C₀ →
  ∀ p p₀ : ℝ, 2 ≤ p → 1 ≤ p₀ →
  ∀ Cstar : ℝ, 0 ≤ Cstar →
  ∀ m : ℝ, 1 < m → m < p → ∃ q₀ : ℝ, 2 ≤ q₀ ∧
  ∀ q ≥ q₀, ∃ C Csupp : ℝ, 0 ≤ C ∧ 1 ≤ Csupp ∧ ∀ (Jorder : ℕ) (Cjet : ℕ → ℝ),
  ∃ Pmin : ℝ, 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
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
    ∀ U : ℕ → LiftStepData n L,
    LiftProductFamily U K φ Ag Fclass σpoly A d c₀ C₀ Jorder m₀ Cjet b κ Cfree →
    ∀ (a : Site (t 0) (t 0)) (r : ℝ), (L : ℝ) ^ k ≤ r →
    let Q := square a (L ^ j)
    let w := ⌈Csupp * (L : ℝ) ^ k * (1 + Real.log (B k)) ^ 18⌉₊
    let innerSquare := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let ν := torusLaw β (t 0) (t 0) n
    let Λ := LiftLabel (X.Grp k) n
    ∀ v, IsExteriorWeight ν Q m v →
    ∀ (F : Λ → Λ → X.LocHistory J n → ℝ),
      (∀ α α' st, F α α' st = -F α' α st) →
      (∀ α α', X.IsLocFuture k (F α α') ∧ MemLp (F α α') (ENNReal.ofReal q) μ) →
      (∀ α α' st, F α α' st ≠ 0 →
        X.pinDescendants K.grid k {α.1, α'.1} ⊆ (innerSquare : Set (Site (t 0) (t 0)))) →
    ∀ (V : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 2 → ℝ),
      Measurable V → (∀ᵐ η ∂ν, IsClass (boxCls β Q V η) (boxArr Q V η)) →
      (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt β) (boxCls β Q V η) ∂ν) ≤ 1 →
      let W := X.pinHatTwo U K.grid b k (fun st => Matrix.of fun α α' => F α α' st)
      |costBoxPairing β Q v W V| ≤
        C * ((L : ℝ) ^ k) ^ 2 * (B k / β) * B k ^ Cstar * pairNorm μ q F

end SigmaModel

