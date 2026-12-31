module

public import SigmaModel.Statements.Excess.Count

/-! e.count.rect (L7288–L7292), c.count.window (L7310–L7318; L6200–L6207). -/

@[expose] public section

namespace SigmaModel

/-- Pointwise comparison, L7286–L7292. Inputs: `CountRealTime.Stmt`,
`LocCylinderPressure.Stmt` and `LocRectanglePressure.Stmt`. The two
partition functions are positive finite integrals and the excited sum converges. -/
def CountRectCompare.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β p : ℝ, 0 < β → IsPressure n β p →
    ∀ D : CountFamily n, ∀ (t w : ℕ) [NeZero t] [NeZero w], ∀ (ht : 3 ≤ t) (hw : 3 ≤ w),
      let v := min t w
      let _ : NeZero v := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide) (le_min ht hw))⟩
      0 ≤ Real.log (1 + D.s β t w) ∧
      Real.log (1 + D.s β t w) ≤ excess n β p t w ∧
      excess n β p t w ≤ ((t : ℝ) * w / (v : ℝ) ^ 2) * excess n β p v v

/-- Rectangular excess and excited count, L7288–L7292. Inputs:
`CountRectCompare.Stmt`, `CountTrace.Stmt` and nonnegativity of the excited sum
from `CountRealTime.Stmt`. -/
def CountRect.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
  ∀ β p : ℝ, β₀ ≤ β → IsPressure n β p → ∀ D : CountFamily n,
    ∀ (t w : ℕ) [NeZero t] [NeZero w], ∀ (ht : 3 ≤ t) (hw : 3 ≤ w),
      let v := min t w
      let _ : NeZero v := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide) (le_min ht hw))⟩
      C * rBeta n β ≤ v →
      0 ≤ Real.log (1 + D.s β t w) ∧
      Real.log (1 + D.s β t w) ≤ excess n β p t w ∧
      excess n β p t w ≤ ((t : ℝ) * w / (v : ℝ) ^ 2) * excess n β p v v ∧
      excess n β p t w ≤
        C * ((t : ℝ) * w / (v : ℝ) ^ 2) * Real.exp (-(c * v / rBeta n β))

/-- Bounded ratios in the window, L7314–L7317 and L6204–L6207.
Use `LocSquareExcess.Stmt` at floor(c*rBeta), with c chosen using a and the
stiffness threshold, and `LocRectanglePressure.Stmt` to compare the pressures. -/
def CountBoundedWindow.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ C₀ β₀ : ℝ, 0 < C₀ ∧ 0 < β₀ ∧
    ∀ β p : ℝ, β₀ ≤ β → IsPressure n β p →
    ∀ R : ℕ, a * rBeta n β ≤ R → (R : ℝ) ≤ b * rBeta n β →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w →
      (R : ℝ) / 4 ≤ t → t ≤ 2 * R → (R : ℝ) / 4 ≤ w → w ≤ 2 * R →
      0 ≤ excess n β p t w ∧ excess n β p t w ≤ C₀

/-- The pressure window, L7310–L7312 and L6200–L6202, proved at L7313–L7318.
Inputs: `CountBoundedWindow.Stmt` and `CountRect.Stmt`. The threshold makes
the full integer window legal. -/
def CountWindow.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a →
    ∃ C₀ β₀ : ℝ, 0 < C₀ ∧ 0 < β₀ ∧
    ∀ β p : ℝ, β₀ ≤ β → IsPressure n β p →
    ∀ R : ℕ, a * rBeta n β ≤ R → 12 ≤ R ∧
    ∀ (t w : ℕ) [NeZero t] [NeZero w],
      (R : ℝ) / 4 ≤ t → t ≤ 2 * R → (R : ℝ) / 4 ≤ w → w ≤ 2 * R →
      0 ≤ excess n β p t w ∧ excess n β p t w ≤ C₀

end SigmaModel
