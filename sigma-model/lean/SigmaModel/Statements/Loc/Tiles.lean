module

public import SigmaModel.Defs.Loc.Tiles
public import SigmaModel.Statements.Loc.Pressure
public import SigmaModel.Statements.Bg.Oper.ReflectionPositivity
public import SigmaModel.Statements.Bg.Oper.HSTrace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! u.s89.rp-obs (L2799), u.s89.chessboard-law (L2801-L2805), l.loc.tiles/i
(L3220-L3224, L3228-L3239) and l.loc.tiles/ii (L3225, L3240). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- Opposite cuts on the current grid lift to cuts into half-block collections at every finer
level. The scalar block rules commute with the cut. `Bg.ReflectionMarkov.Stmt` and
`Bg.ReflectionTorusBond.Stmt` give the nonnegative reflected form. Tests are bounded measurable. -/
def LocObservationReflection.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ), (ordinaryGrid φ L).IsRegular A →
    ∀ (β : ℝ), 0 < β → ∀ (b : ℕ → ℝ) (i : ℕ), (∀ k < i, 0 < b k) →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w →
    let X := rectChain (towerSide L t i) (towerSide L w i)
    ∀ (o : Site (towerSide L t i i) (towerSide L w i i)) (d : Fin 2),
      (if d = 0 then Even t else Even w) →
      let μ := X.locMarginal (n := n) (fun _ => ordinaryGrid φ L) b β i
      μ.map (fun q => q ∘ locBondReflection o d) = μ ∧
      ∀ f : Config (X.Grp i) n → ℝ, Measurable f → (∃ C, ∀ q, |f q| ≤ C) →
        DependsOn f (locCutHalf o d) → 0 ≤ ∫ q, f q * f (q ∘ locBondReflection o d) ∂μ

/-- Chessboard estimate in the integer-power formulation of `Bg.Chessboard.Stmt).
A reflected form supplies the two Cauchy–Schwarz inequalities. The tests, and hence both
the original and fully disseminated products, are bounded measurable. -/
def LocChessboardLaw.Stmt : Prop :=
  ∀ (n a b W : ℕ) [NeZero a] [NeZero b], 3 ≤ n → 2 ≤ W →
    ∀ (μ : Measure (Config (Site (2 * a * W) (2 * b * W)) n)) [IsProbabilityMeasure μ],
    (∀ o d, μ.map (fun q => q ∘ locBondReflection o d) = μ) →
    (∀ o d (f : Config (Site (2 * a * W) (2 * b * W)) n → ℝ),
      Measurable f → (∃ C, ∀ q, |f q| ≤ C) → DependsOn f (locCutHalf o d) →
      0 ≤ ∫ q, f q * f (q ∘ locBondReflection o d) ∂μ) →
    ∀ (o : Site (2 * a * W) (2 * b * W))
      (F : Site (2 * a) (2 * b) → LocTileTest W n), (∀ z, (F z).IsAdmissible) →
      let I := fun (f : Site (2 * a) (2 * b) → LocTileTest W n) =>
        ∫ q, ∏ z, f z (locMirrorTile W o z q) ∂μ
      I F ^ (2 * a * (2 * b)) ≤ ∏ z, I (fun _ => F z)

/-- The small-torus comparison for arbitrary translated tile tests. Use unit tests off the
chosen tiles. `LocChessboardLaw.Stmt` gives dissemination, the row strip uses
`Bg.HSGramPowerBounds.Stmt`, and Hölder bounds the four-copy integral. -/
def LocTileMoment.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ β p : ℝ, 0 < β → IsPressure n β p →
    ∀ (a b W : ℕ) [NeZero a] [NeZero b] [NeZero W], 2 ≤ W →
    ∀ (o : Site (2 * a * W) (2 * b * W)) (I : Finset (Site (2 * a) (2 * b)))
      (F : Site (2 * a) (2 * b) → LocTileTest W n), (∀ z ∈ I, (F z).IsAdmissible) →
    let μ := torusLaw β (2 * a * W) (2 * b * W) n
    let ν := torusLaw β (2 * W) (2 * W) n
    let g := excess n β p (2 * W) (2 * W)
    ∫ q, ∏ z ∈ I, F z (locTileView W
      (o + ((↑(W * z.1.val) : ZMod (2 * a * W)), (↑(W * z.2.val) : ZMod (2 * b * W))))
      false false q) ∂μ ≤
      ∏ z ∈ I, Real.exp (g / 4) *
        (eLpNorm (fun q => F z (locTileView W 0 false false q)) 4 ν).toReal

/-- Choice of the tile size and its pressure factor. Uses the bounded square excess consequence
of `LocPressure.Stmt` and the grid relation `IsRemaining` at each of the two lengths. -/
def LocTileScale.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → IsDyadic L →
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ β p : ℝ, IsPressure n β p →
    ∀ (j : ℕ) (B : ℝ), IsRemaining n β ((L : ℝ) ^ j) B → B₀ ≤ B →
    B ^ (20 : ℕ) < (L : ℝ) ^ j →
    ∃ (W : ℕ) (_ : NeZero W), 2 ≤ W ∧ IsDyadic W ∧
      (W : ℝ) ≤ (L : ℝ) ^ j * B ^ (-4 : ℤ) ∧
      (L : ℝ) ^ j * B ^ (-4 : ℤ) < 2 * W ∧ 2 * W ∣ L ^ j ∧
      excess n β p (2 * W) (2 * W) ≤ (((n : ℝ) - 1) / 2 + 1) * Real.log B

/-- Scale geometry in the proof of l.loc.tiles/ii (L3240). The grid is dyadic and shortening
the period to twice the tile size changes `B` by at most a factor two at the stated threshold.
`IsRemaining` gives the increasing-branch value at the auxiliary square. -/
def LocDyadicTileGeometry.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → IsDyadic L →
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ β : ℝ,
    ∀ (j : ℕ) (B : ℝ), IsRemaining n β ((L : ℝ) ^ j) B → B₀ ≤ B →
    B ^ (20 : ℕ) < (L : ℝ) ^ j →
    ∃ (W : ℕ) (_ : NeZero W), 2 ≤ W ∧ IsDyadic W ∧
      (W : ℝ) ≤ (L : ℝ) ^ j * B ^ (-4 : ℤ) ∧
      (L : ℝ) ^ j * B ^ (-4 : ℤ) < 2 * W ∧ 2 * W ∣ L ^ j ∧
      ∃ B', IsRemaining n β (2 * (W : ℝ)) B' ∧ B ≤ B' ∧ B' ≤ 2 * B

/-- Both parts of l.loc.tiles (L3220-L3226). -/
def LocTiles.Stmt : Prop := LocTileMoment.Stmt ∧ LocTileScale.Stmt

end SigmaModel
