module

public import SigmaModel.Statements.Loc.Pressure

/-! t.loc.pressure (L3122–L3129, L3202–L3216).
Estimates at the mesh nodes and for the reference term. -/

@[expose] public section

namespace SigmaModel

/-- Values at the nodes of one mesh (L3202-L3211, 380 lines). Either the bare estimate applies at
the sides themselves, or there is a mesh `h` which is small against the sides and carries the
asymptotics at all nodes within `2h`. Inputs: `RegularSetupExists.Stmt` (part Drift) for one run
with its forms, edge roots, zero initial volume scalar and the prefixes of every length on all
admitted tori (the square prefixes of Theorem B are not enough), `LocPinLower.Stmt`,
`LocPinUpper.Stmt`, `LocBulkLower.Stmt`, `LocBulkUpper.Stmt` and `LocLogDet.Stmt`. Use
`LocRectanglePrefix.Stmt` for the rectangular density. The Gibbs integrals are positive on legal
rectangles. -/
def LocPressureNodes.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ A : ℕ, ∀ r₀ r₁ : ℝ, 0 < r₀ → r₀ ≤ r₁ →
    ∃ C B₀ : ℝ, 0 < C ∧ 1 < B₀ ∧ ∀ β p : ℝ, IsPressure n β p →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w → LocAspect r₀ r₁ t w →
    ∀ B, IsRemaining n β w B → B₀ ≤ B →
      |excess n β p t w - locPressureRef n B t w| ≤ C * locPressureErr A w B ∨
      ∃ h : ℕ, 1 ≤ h ∧ 3 + h ≤ h * (t / h) ∧ 3 + h ≤ h * (w / h) ∧
        ((h : ℝ) / w) ^ 2 ≤ C * locPressureErr A w B ∧
        ∀ (t' w' : ℕ) [NeZero t'] [NeZero w'], 3 ≤ t' → 3 ≤ w' → h ∣ t' → h ∣ w' →
          |(t' : ℝ) - t| ≤ 2 * h → |(w' : ℝ) - w| ≤ 2 * h →
          |excess n β p t' w' - locPressureRef n B t' w'| ≤ C * locPressureErr A w B

/-- Second-order interpolation errors of the shape term (L3216, 120 lines from
`LocShapeSeries.Stmt`). One statement serves both coordinates and both signs. -/
def LocShapeInterpolation.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ r₀ r₁ : ℝ, 0 < r₀ → r₀ ≤ r₁ → ∃ C : ℝ, 0 < C ∧
    ∀ (B : ℝ) (t w h : ℕ), 0 < B →
    LocAspect r₀ r₁ t w → 1 ≤ h → 3 + h ≤ h * (t / h) → 3 + h ≤ h * (w / h) →
    let R := locPressureRef n B
    let t₀ := h * (t / h)
    let w₀ := h * (w / h)
    let x := ((t : ℝ) - t₀) / h
    let y := ((w : ℝ) - w₀) / h
    (∀ c ∈ ({w₀ - h, w₀, w₀ + h, w} : Finset ℕ),
      |R t c - ((1 - x) * R t₀ c + x * R (t₀ + h) c)| ≤ C * ((h : ℝ) / w) ^ 2 ∧
      |R t c - ((1 + x) * R t₀ c - x * R (t₀ - h) c)| ≤ C * ((h : ℝ) / w) ^ 2) ∧
    ∀ a ∈ ({t₀ - h, t₀, t₀ + h, t} : Finset ℕ),
      |R a w - ((1 - y) * R a w₀ + y * R a (w₀ + h))| ≤ C * ((h : ℝ) / w) ^ 2 ∧
      |R a w - ((1 + y) * R a w₀ - y * R a (w₀ - h))| ≤ C * ((h : ℝ) / w) ^ 2

end SigmaModel

