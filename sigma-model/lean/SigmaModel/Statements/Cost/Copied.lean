module

public import SigmaModel.Statements.Pin.Primitive
public import SigmaModel.Statements.Cost.LiftLabels
public import SigmaModel.Statements.Cost.Lifted
public import SigmaModel.Statements.Cost.Fixed

/-! u.s1213.copied (L4921–L4951), the lifted unit rotation that fixes its spin.
The same action and lift orders are used in Pin and in the label estimates. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

open FormCalc

/-- The normalized bound of L4946–L4951 for the unit array of L4936. The shared
local-action moment and lower orders come from `PinPrimitive.Stmt` at accuracy ten.
The vector-inverse order is internal to this estimate. The lifted field uses `pinHatOne`.
Inputs are `CostCopiedAdjoint.Stmt`, `CostLabelOneLift.Stmt`, `CostLabelTwoLift.Stmt`
and `CostCopiedScaleSum.Stmt`. Smoothness and `LiftHistory.Stmt` give measurable
integrable lifted fields; the primitive supplies the coefficient moments.
`RegularSetup.liftRegularHistory` supplies the primitive's history. -/
def CostCopiedBound.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (Fclass : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ (d : ℕ → ℕ) (c₀ C₀ : ℝ), (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < c₀ → c₀ ≤ C₀ →
  ∀ p p₀ : ℝ, 2 ≤ p → 1 ≤ p₀ →
  ∀ Cstar : ℝ, 0 ≤ Cstar → ∀ m : ℝ, 1 < m → m < p →
  ∃ q₀ : ℝ, 2 ≤ q₀ ∧ ∀ q ≥ q₀,
  ∃ (actionMin : ℝ) (liftMin : ℕ) (qScore : ℝ≥0), 0 < actionMin ∧ 2 * q ≤ (qScore : ℝ) ∧
  ∀ actionOrder ≥ actionMin, ∀ Jorder ≥ liftMin, ∀ (Cjet : ℕ → ℝ) (Cscore : ℝ), 0 < Cscore →
  ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ D₀ Bmin : ℝ,
    max Pper (Cstar + 12) ≤ D₀ ∧ 1 < Bmin ∧
  ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag Fclass cg cs Cst A σpoly β M₀ b B Y κ Cfree O ε →
    ∀ (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    let X := rectChain t t
    ∀ (j m₀ : ℕ), Bmin ≤ B j →
    X.IsAdmitted K.grid s A J → 3 ≤ t 0 → m₀ < J →
    (∃ i, J ≤ i ∧ LocMarginAt L s.N m₀ i (t 0) (t 0) (B m₀) Pper) →
    LocMarginAt L s.N m₀ j (t 0) (t 0) (B m₀) Pper →
    IsCostPast n L β p₀ p B j →
    (∀ l ≤ m₀, ∀ (R : ℕ) [NeZero R], 3 ≤ R → L ^ l ∣ R → ∀ a : Site R R,
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ l * B l ^ (-p₀)) a (L ^ l))
        (⌈4 * p⌉₊ : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (B l ^ Cstar * (B l / β))) →
    ∀ U : ℕ → LiftStepData n L,
    LiftProductFamily U K φ Ag Fclass σpoly A d c₀ C₀ Jorder m₀ Cjet b κ Cfree →
    (∀ i < m₀, SpinScoreLe K X β b i (U i).localAction qScore (Cscore * (b i) ^ (-actionOrder))) →
    ∀ (a : Site (t 0) (t 0)) (r : ℝ), (L : ℝ) ^ m₀ * B m₀ ^ D₀ ≤ r → r ≤ (L : ℝ) ^ j →
    let Q := square a (L ^ j)
    let w := ⌈(L : ℝ) ^ m₀ * B m₀ / 2⌉₊
    let inside := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
    ∀ (k : Fin (J + 1)), k.val ≤ m₀ →
    ∀ (S : Set (X.Grp k)) (F : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ),
      PinStart X k S F → X.pinDescendants K.grid k S ⊆ (inside : Set (Site (t 0) (t 0))) →
      slowNorm β r Q (2 * m) (X.pinHatOne U K.grid b k F) (torusLaw β (t 0) (t 0) n) ≤
        ENNReal.ofReal (C * (L : ℝ) ^ j * Real.sqrt (B k / β) * B k ^ (-7 : ℝ))

end SigmaModel

