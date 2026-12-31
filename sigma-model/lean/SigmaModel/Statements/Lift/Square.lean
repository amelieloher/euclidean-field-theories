module

public import SigmaModel.Statements.Lift.SquareMatrices
public import SigmaModel.Statements.Bg.Lp.CellSquare

/-!
# Spatial square function: mixed norms

l.lift.square/pred, l.lift.square/sum and e.lift.bands, L4170–L4236.
`MemLp` includes measurability and finiteness of the entry norms. The kernels and the
cell averages are finite linear combinations, so the same applies to their outputs.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix
namespace SigmaModel

open Bg.MixedNorm (squareNorm)

/-- l.lift.square/pred, L4170–L4174 and L4184–L4194. From `LiftPredMatrices`
and `Bg.MixedNorm.Schur`. -/
def LiftSquarePred.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass), ∃ (B : ℝ) (L₀ : ℕ), 0 < B ∧
    ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → 1 ≤ L → L₀ ≤ L →
      let g := fun _ : ℕ => ordinaryGrid φ L
      (g 0).IsRegular A → ∀ κ C, (∀ j, IsForm F (κ j)) → IsFreeTower g κ C →
      ∀ (i m : ℕ) (X : TorusChain), X.IsCompatible g (i + m) →
      ∀ {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
        (μ : Measure Ω) (p : ℝ) (f : X.Grp (i + m) → Ω → E), 2 ≤ p →
        (∀ y, MemLp (f y) (ENNReal.ofReal p) μ) →
        let u := liftKernelAct (X.liftPred g C i m) f
        let du := liftSpatialGrad (X.per i).step u
        let df := liftSpatialGrad (X.per (i + m)).step f
        (∀ x, MemLp (u x) (ENNReal.ofReal p) μ) ∧
        (∀ e, MemLp (du e) (ENNReal.ofReal p) μ) ∧
        squareNorm μ p u ≤ B * (L : ℝ) ^ m * squareNorm μ p f ∧
        squareNorm μ p du ≤ B * squareNorm μ p df

/-- e.lift.bands, L4196–L4211. From `LiftBandCoarseMatrices`, `LiftBandFineMatrices`
and `Bg.MixedNorm.Schur`. Both the final band and the diagonal are included. -/
def LiftBands.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass), ∃ (B ε : ℝ) (L₀ : ℕ), 0 < B ∧ 0 < ε ∧ 2 ≤ L₀ ∧
    ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → L₀ ≤ L →
      let g := fun _ : ℕ => ordinaryGrid φ L
      (g 0).IsRegular A → ∀ κ C, (∀ j, IsForm F (κ j)) → IsFreeTower g κ C →
      ∀ (i k h j : ℕ) (X : TorusChain), h ≤ k → j ≤ k → X.IsCompatible g (i + k) →
      ∀ {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
        (μ : Measure Ω) (p : ℝ) (f : X.Grp (i + j) → Ω → E), 2 ≤ p →
        (∀ y, MemLp (f y) (ENNReal.ofReal p) μ) →
        let u := liftKernelAct (X.liftBand g i k h * X.liftGradPred g C i j) f
        (∀ e, MemLp (u e) (ENNReal.ofReal p) μ) ∧
        squareNorm μ p u ≤ B * (L : ℝ) ^ (-ε * (((h : ℤ) - j).natAbs - 1 : ℕ)) *
          squareNorm μ p f

/-- l.lift.square/sum, nested-cell inequality (L4224–L4231).
The case k = 0 consists of just the initial average. Input: `Bg.LpCellSquare.CellBound`. -/
def LiftCellSquare.Stmt : Prop :=
  ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → 1 ≤ L →
    let g := fun _ : ℕ => ordinaryGrid φ L
    ∀ (i k : ℕ) (X : TorusChain), X.IsCompatible g (i + k) →
    ∀ {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (μ : Measure Ω) (p : ℝ) (u : EdgeOf (X.Grp i) → Ω → E), 2 ≤ p →
      (∀ e, MemLp (u e) (ENNReal.ofReal p) μ) →
      squareNorm μ p u ^ 2 ≤ (p - 1) * ∑ h ∈ Finset.range (k + 1),
        squareNorm μ p (liftKernelAct (X.liftBand g i k h) u) ^ 2

/-- l.lift.square/sum, L4175–L4178 and L4224–L4236. Input: `LiftBands`,
`LiftCellSquare`, `Bg.MixedNorm.Counting`, `Bg.MixedNorm.Young` and
`Bg.MixedNorm.BandKernel`. The moment order is fixed after the lower bound on L. -/
def LiftSquareSum.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass), ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ (p : ℝ), 2 ≤ p → ∃ B : ℝ, 0 < B ∧
    ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → L₀ ≤ L →
      let g := fun _ : ℕ => ordinaryGrid φ L
      (g 0).IsRegular A → ∀ κ C, (∀ j, IsForm F (κ j)) → IsFreeTower g κ C →
      ∀ (i k : ℕ) (X : TorusChain), X.IsCompatible g (i + k) →
      ∀ {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (μ : Measure Ω) (f : ∀ j : ℕ, X.Grp (i + j) → Ω → E),
        (∀ j ≤ k, ∀ y, MemLp (f j y) (ENNReal.ofReal p) μ) →
        let u := fun x ω => ∑ j ∈ Finset.range (k + 1),
          liftKernelAct (X.liftPred g C i j) (f j) x ω
        let du := liftSpatialGrad (X.per i).step u
        (∀ e, MemLp (du e) (ENNReal.ofReal p) μ) ∧
        squareNorm μ p du ^ 2 ≤ B * ∑ j ∈ Finset.range (k + 1), squareNorm μ p (f j) ^ 2

end SigmaModel
