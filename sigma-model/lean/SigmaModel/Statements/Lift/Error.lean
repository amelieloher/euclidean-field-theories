module

public import SigmaModel.Statements.Lift.ErrorLocal
public import SigmaModel.Statements.Bg.Lp.LpTools

/-!
# Centering the defect

e.lift.error (L3856–L3862) and p.lift.one/error (L3993–L3995,
L4058–L4069). The same explicit kernel is used at every moment order.
The order of the local action and J are fixed before the moment used to test the defect.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal
namespace SigmaModel

/-- e.lift.error, L3856–L3862. Inputs: `LocHistoryKernels`, `LocHistoryMarginals`,
`BlockKernel` and rotation integration by parts. The positive smooth normalized density
justifies compact differentiation of its integral.
The array A is held fixed, so this equality can be applied after evaluating a
future-measurable array with the whole future as parameter. -/
def LiftDefectMeanZero.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) (X : TorusChain),
      X.IsCompatible g J → (∀ j < J, (g j).IsRegular A ∧ 0 < b j) →
      ∀ i < J, ∀ (U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n), LiftSmoothKernel U →
      ∀ (V : Config (X.Grp (i + 1)) n) (a : LiftLabel (X.Grp (i + 1)) n → ℝ),
      let π := X.locBelow g b β i V
      let D := X.liftReverseAction (n := n) g b β i
      let input := fun q => liftDiv (fun q' => D q' V) (fun q' => U q' V *ᵥ a) q
      let output := fun q => ∑ α, a α * liftBasisDeriv α (D q) V
      Integrable input π ∧ Integrable output π ∧
      (∫ q, input q ∂π) = 0 ∧ (∫ q, output q ∂π) = 0

/-- Common quantifiers for the defect before and after removal of the output term.
The local action input is `SpinScoreLe` for the supplied remainder in `D`. -/
def LiftOneFault (centered : Bool) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ),
      LocRegularRules K φ L A C_L σpoly → (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) →
      0 < c → c ≤ C →
    ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ → ∀ M : ℝ, 0 < M → ∃ J₀ : ℕ,
    ∀ Jorder ≥ J₀, ∀ (Cjet : ℕ → ℝ),
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ Pper : ℝ, P₀ ≤ Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (p : ℝ≥0), 1 ≤ p → ∀ Cscore : ℝ, 0 < Cscore → ∃ Cerror : ℝ, 0 < Cerror ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
      (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
      LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ → B₀ ≤ B m₀ →
      let X := rectChain t w
      let μ := X.locHistoryLaw (n := n) K.grid b β J
      ∀ (i : Fin J), i.val < m₀ → ∀ (D : LiftStepData n L),
        D.Matches K b κ Cfree i → D.IsLocal φ A F σpoly C_L d Cjet →
        D.order = Jorder → D.upper = C →
        (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
        SpinScoreLe K X β b i D.localAction p (Cscore * (b i) ^ (-M - 2)) →
        ∀ (α : LiftLabel (X.Grp (i.val + 1)) n),
          let z := fun q : X.LocHistory J n =>
            X.liftError K.grid b β i (D.kernel X i) (Pi.single α 1) (q i.castSucc) (q i.succ)
          if centered then
            MemLp z (p : ℝ≥0∞) μ ∧
              eLpNorm z (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (Cerror * (b i) ^ (-M))
          else
            ∃ out : Config (X.Grp (i.val + 1)) n → ℝ,
              MemLp out (p : ℝ≥0∞) (X.locMarginal K.grid b β (i.val + 1)) ∧
              let r := fun q : X.LocHistory J n => z q - out (q i.succ)
              MemLp r (p : ℝ≥0∞) μ ∧
                eLpNorm r (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (Cerror * (b i) ^ (-M))

/-- p.lift.one/error, approximation by an output term (L4058–L4068).
Inputs: `LiftJointDivergence`, `LiftGluing`, `LiftErrorGrowth`, the Loc chord tails and
`SpinScoreLe`. The piecewise leading output term is measurable since the chord
test is closed and the leading function on the chart is smooth. -/
def LiftOneErrorApprox.Stmt : Prop := LiftOneFault false

/-- p.lift.one/error (L3993–L3995 and L4069). Inputs: `LiftOneErrorApprox`,
`LiftDefectMeanZero`, `LocHistoryKernels` and Jensen for the reverse kernel.
The order threshold and the lift are the same at every fixed p. -/
def LiftOneError.Stmt : Prop := LiftOneFault true

end SigmaModel

