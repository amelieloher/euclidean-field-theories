module

public import SigmaModel.Defs.Cost.Testing
public import SigmaModel.Statements.Lift.History
public import SigmaModel.Statements.FormCalc.Subdivision

/-!
# e.cost.fixed and u.s1213.copied (L4921–L4988)

The fixed-rotation estimate is for the literal copy. Its proof uses the Lift difference
bound and the conditional weak identity of `t.pin.primitive` for the same lift.
`CostCopiedBound.Stmt` uses the scale sum below. Measurability is from `LiftHistory.Stmt`
and `Bg.FibreMeasurable.Stmt`; the original coefficient arrays have bounded length.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open FormCalc

/-- L4942–L4951, the numerical sum after applying the two label estimates and
conditional integration by parts. `K` is the growth exponent of the primitive,
chosen before the accuracy (ten here). `D₀ ≥ Cstar + 12` puts the sum in units
of the copied cost. -/
def CostCopiedScaleSum.Stmt : Prop :=
  ∀ (L : ℕ), 2 ≤ L → ∀ (c C Cstar K D₀ : ℝ), 0 < c → 0 ≤ C → 0 ≤ Cstar → 0 ≤ K →
    Cstar + 12 ≤ D₀ → ∃ A Bmin : ℝ, 0 ≤ A ∧ 1 < Bmin ∧
    ∀ (m₀ k : ℕ) (B : ℕ → ℝ), k ≤ m₀ → Bmin ≤ B m₀ →
      (∀ i j, i ≤ j → j ≤ m₀ →
        c * ((j - i : ℕ) : ℝ) ≤ B i - B j ∧ B i - B j ≤ C * ((j - i : ℕ) : ℝ)) →
      ∀ r : ℝ, (L : ℝ) ^ m₀ * B m₀ ^ D₀ ≤ r →
      (∑ l ∈ Finset.range k,
        ((L : ℝ) ^ l * B l ^ Cstar * (1 + Real.log (B l)) ^ 30 /
          (r * Real.sqrt (B k)) * (B l / B k) ^ K +
        Real.sqrt (B l / B k) * B l ^ (-10 : ℝ))) ≤ A * B k ^ (-7 : ℝ)

/-- A smooth future array fixing its level-k spins has small cost when copied
(L4928–L4935 and L4953–L4988). The moment per cell is counted by its microscopic
descendants, with signs from the Lift basis. `LocPrefixExtension.Stmt` supplies the margin.
Use `CostHigherMoment.Stmt` to choose the power for `CostCopiedBound.Stmt` internally.
`SpinActionSmoothing.Stmt` supplies the remainders, `LiftChart.Stmt` the chart bounds, and
`CostLabelOneLift.Stmt` the horizontal-part estimate. `RegularSetup` supplies the inputs
for Spin smoothing and, with the rectangle geometry, the Lift history. -/
def CostFixedRotation.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (Fclass : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ p p₀ : ℝ, 2 ≤ p → 1 ≤ p₀ →
  ∀ m : ℝ, 1 < m → m < p → ∃ q₀ : ℝ, 2 ≤ q₀ ∧
  ∀ q ≥ q₀, ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin,
  ∃ D₀ Bmin : ℝ, Pper ≤ D₀ ∧ 1 < Bmin ∧
  ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag Fclass cg cs Cst A σpoly β M₀ b B Y κ Cfree O ε →
    ∀ (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    let X := rectChain t t
    ∀ (j m₀ k : ℕ) (hk : k ≤ m₀) (hm : m₀ ≤ J), Bmin ≤ B j →
    X.IsAdmitted K.grid s A J → 3 ≤ t 0 → m₀ < J →
    (∃ i, J ≤ i ∧ LocMarginAt L s.N m₀ i (t 0) (t 0) (B m₀) Pper) →
    LocMarginAt L s.N m₀ j (t 0) (t 0) (B m₀) Pper →
    IsCostPast n L β p₀ p B j →
    ∀ (a : Site (t 0) (t 0)) (r : ℝ), (L : ℝ) ^ m₀ * B m₀ ^ D₀ ≤ r →
      r ≤ (L : ℝ) ^ j →
    let Q := square a (L ^ j)
    let w := ⌈(L : ℝ) ^ m₀ * B m₀⌉₊
    let inside := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let ν := torusLaw β (t 0) (t 0) n
    let Λ := LiftLabel (X.Grp (0 + k)) n
    ∀ (F : Λ → X.LocHistory J n → ℝ), (∀ α, X.IsLocFuture k (F α)) →
      (∃ G : (∀ i : Fin (J + 1), X.Grp i → Amb n) → (Λ → ℝ), ContDiff ℝ ∞ G ∧
        ∀ state α, G (fun i => Bg.ambientConfig (state i)) α = F α state) →
      (∀ α state, F α state ≠ 0 → X.liftResamplingSites K.grid k {α.1} ⊆ inside) →
      let size := fun (x : X.Grp (0 + k)) (state : X.LocHistory J n) =>
        Real.sqrt (∑ τ : Bg.RotPlane n, F (x, τ) state ^ 2)
      (∀ x state, size x state ≤ B k) →
      let i : Fin (J + 1) := ⟨0 + k, Nat.lt_succ_of_le (by
        simpa only [Nat.zero_add] using hk.trans hm)⟩
      (∀ x state, liftGenerator (fun α => F α state) x (state i x) = 0) →
      let h := X.liftCopy K.grid 0 k
      let U := fun η I => X.liftHat K.grid b
        (fun state => costOneAction h (fun α => F α state) (state 0) I) η
      let Am := ((Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q, ∫⁻ state,
        ENNReal.ofReal (size (X.liftAncestor K.grid 0 k x) state ^ (2 * q)) ∂μ) ^
        (2 * q)⁻¹
      slowNorm β r Q (2 * m) U ν ≤
        ENNReal.ofReal (C * (L : ℝ) ^ j * Real.sqrt (B k / β)) *
          (ENNReal.ofReal (B k ^ (-1 / 2 : ℝ)) * Am + ENNReal.ofReal (B k ^ (-5 : ℝ)))

/-- The scalar-prediction term in L4965–L4976 and L4983–L4986.
`LiftPredMatrices.Stmt` and the free predictor give constant preservation and exponential decay.
The chord estimate and `CostFixedCrossings.Stmt` give the crossing gain using either endpoint.
The counting norm on the right converts to the area moment for fields supported in Q.
`RegularSetup` supplies the free predictor, and `RegularSetup.liftRegularHistory` the history;
`MemLp` supplies the coefficient moments. -/
def CostFixedPrediction.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (Fclass : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ q : ℝ, 2 ≤ q →
  ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
  ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag Fclass cg cs Cst A σpoly β M₀ b B Y κ Cfree O ε →
    ∀ (J m₀ : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    let X := rectChain t t
    Bmin ≤ B m₀ →
    X.IsAdmitted K.grid s A J → 3 ≤ t 0 → m₀ < J →
    (∃ i, J ≤ i ∧ LocMarginAt L s.N m₀ i (t 0) (t 0) (B m₀) Pper) →
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    ∀ (l h : ℕ) (hk : (l + 1) + h ≤ J), (l + 1) + h ≤ m₀ →
      let k := (l + 1) + h
      let atK : Fin (J + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      let atL : Fin (J + 1) := ⟨l, Nat.lt_succ_of_le (by omega)⟩
      ∀ F : X.Grp k → X.LocHistory J n → Matrix (Fin n) (Fin n) ℝ,
        (∀ y, X.IsLocFuture k (F y) ∧
          MemLp (fun state => Real.sqrt (soNormSq (F y state))) (ENNReal.ofReal (2 * q)) μ) →
        (∀ y state, (F y state).transpose = -F y state ∧
          Matrix.toEuclideanLin (F y state) (state atK y : Amb n) = 0) →
        let P₀ := X.liftPred K.grid Cfree l 1
        let G := fun y state => F (X.liftAncestor K.grid (l + 1) h y) state
        let horizontal := fun x (state : X.LocHistory J n) =>
          let Δ := G (X.liftAncestor K.grid l 1 x) state - ∑ y, P₀ x y • G y state
          Matrix.toEuclideanLin Δ (state atL x : Amb n)
        Bg.MixedNorm.squareNorm μ q horizontal ≤
          C * (1 + (k - l : ℕ)) * B k ^ (-1 / 2 : ℝ) * (L : ℝ) ^ ((k - l : ℕ) / (2 : ℝ)) *
            Bg.MixedNorm.squareNorm μ (2 * q) (fun y state => Real.sqrt (soNormSq (F y state)))

end SigmaModel

