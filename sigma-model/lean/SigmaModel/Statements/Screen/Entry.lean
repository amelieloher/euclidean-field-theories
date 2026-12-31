module

public import SigmaModel.Defs.Screen.Profiles
public import SigmaModel.Defs.Loc.Pressure

/-!
# Entry length and trace tests
l.scr.entry and e.scr.exterior, L5705–L5725 and L5850–L5854.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc Bg

/-- The quantitative entry data from L5707–L5725. Fixing j₀ here lets both
the pressure comparison and the decay theorem use the same weak periods. -/
def HasScreenEntry (n L : ℕ) (H : ℝ) (j₀ : ℕ) (c C β₀ : ℝ) : Prop :=
  0 < c ∧ 0 < C ∧ H ≤ β₀ ∧
  ∀ β ≥ β₀,
    j₀ ≤ gridTop n L H β ∧
    let J := gridTop n L H β - j₀
    let r₀ := screenBase n L j₀ H β
    let R := 2 * screenWidth r₀
    c * rBeta n β ≤ r₀ ∧ (r₀ : ℝ) ≤ C * rBeta n β ∧
    (∀ (p : ℝ) [NeZero R], IsPressure n β p → excess n β p R R ≤ C) ∧
    ∃ B : ℕ → ℝ, IsScreenScaleData n L J C β B ∧
      ∀ [NeZero R], ∀ j ≤ J, ∀ a : Site R R,
        eLpNorm (screenTraceTest L r₀ j β (B j) a) 12 (torusLaw β R R n) ≤
          ENNReal.ofReal C

/-- l.scr.entry, L5707–L5725. Uses ScreenScale.Stmt, LocSquareExcess.Stmt and
CostTraceFactorTwo.Stmt at moment twelve and p₀=1. The corrected statement makes the β threshold
and the level domain explicit. Bg.CostSmooth.Stmt gives measurable finite trace tests. -/
def ScreenEntry.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ (L : ℕ), L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ (j₀ : ℕ) (c C β₀ : ℝ), HasScreenEntry n L H j₀ c C β₀

/-- e.scr.exterior, L5850–L5854 and L6102–L6103, L6163. Uses
FormCalc.TraceRatioBounds.Stmt. The maximum includes the unit test and is attained by one test
when it exceeds one. The monotonicity compares boxes under the same law. -/
def ScreenTraceMaximum.Stmt : Prop :=
  ∀ (n L J t w side : ℕ), 3 ≤ n → 2 ≤ L → IsScreenBox t w side →
    ∀ (β : ℝ) (B : ℕ → ℝ), 0 < β → (∀ j ≤ J, 0 < B j) →
    ∀ (a : Site t w) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      let X := square a side
      let r₀ := L ^ J
      let T := screenTraceBound L r₀ J β B X μ
      1 ≤ T ∧ T < ⊤ ∧
      (T = 1 ∨ ∃ j ≤ J, ∃ b ∈ X, square b (L ^ j) ⊆ X ∧
        T = eLpNorm (screenTraceTest L r₀ j β (B j) b) 2 μ ^ 2) ∧
      ∀ Y ⊆ X, screenTraceBound L r₀ J β B Y μ ≤ T

end SigmaModel
