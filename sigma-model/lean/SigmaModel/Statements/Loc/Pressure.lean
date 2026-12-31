module

public import SigmaModel.Defs.Loc.Pressure

/-! t.loc.pressure (statement L3122-L3129, proof L3131-L3217). -/

@[expose] public section

namespace SigmaModel

/-- The weak-scale excess with a uniform aspect interval and stiffness threshold.
`IsPressure` denotes the limit supplied by `LocRectanglePressure.Stmt` (L2779).
`LocLogDet.Stmt` supplies convergence of the shape series for positive aspect.
The node estimate uses `TheoremB.Stmt`, the two pin bounds and the two bulk bounds.
`locPressureFromNodes` uses `LocPressureNodes.Stmt`, `LocShapeInterpolation.Stmt`
and `LocRectanglePressure.Stmt`. All Gibbs integrals are positive by compact integration. -/
def LocPressure.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ A : ℕ, ∀ r₀ r₁ : ℝ, 0 < r₀ → r₀ ≤ r₁ →
    ∃ C B₀ : ℝ, 0 < C ∧ 1 < B₀ ∧ ∀ β p : ℝ, IsPressure n β p →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w → LocAspect r₀ r₁ t w →
    ∀ B, IsRemaining n β w B → B₀ ≤ B →
      |excess n β p t w - ((n : ℝ) - 1) / 2 * Real.log B -
        locPressureShape n ((t : ℝ) / w)| ≤
      C * ((w : ℝ)⁻¹ ^ 2 + B ^ (-(1 / 2 : ℝ)) * (1 + Real.log B) ^ A)

/-- Bounded square excess, the consequence used at L3240, L5721, L6204 and L7314.
The survey's proof uses the bounded determinant remainder and the lower bulk comparison.
The result also follows from `LocPressure.Stmt` on the singleton aspect interval. -/
def LocSquareExcess.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C B₀ : ℝ, 0 < C ∧ 1 < B₀ ∧
    ∀ β p : ℝ, IsPressure n β p →
    ∀ (w : ℕ) [NeZero w], 3 ≤ w → ∀ B, IsRemaining n β w B → B₀ ≤ B →
      excess n β p w w ≤ ((n : ℝ) - 1) / 2 * Real.log B + C

/-- The interpolation data from L3202-L3216, including the directly estimated bounded
bare rectangles. Sample periods are stored as natural numbers shifted by three.
The coefficients are those of the two successive convexity comparisons at L3214.
`LocLogDet.Stmt`, the two pin bounds and two bulk bounds estimate the sample errors.
The shape series is smooth on the chosen compact aspect interval. -/
def LocPressureMesh.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ A : ℕ, ∀ r₀ r₁ : ℝ, 0 < r₀ → r₀ ≤ r₁ →
    ∃ C B₀ : ℝ, 0 < C ∧ 1 < B₀ ∧ ∀ β p : ℝ, IsPressure n β p →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w → LocAspect r₀ r₁ t w →
    ∀ B, IsRemaining n β w B → B₀ ≤ B →
    let err := (w : ℝ)⁻¹ ^ 2 + B ^ (-(1 / 2 : ℝ)) * (1 + Real.log B) ^ A
    let ref := fun (t w : ℕ) =>
      ((n : ℝ) - 1) / 2 * Real.log B + locPressureShape n ((t : ℝ) / w)
    ∃ (k : ℕ) (t' w' : Fin k → ℕ) (lo hi : Fin k → ℝ),
      let G := fun j => excess n β p (t' j + 3) (w' j + 3)
      let R := fun j => ref (t' j + 3) (w' j + 3)
      (∀ j, |G j - R j| ≤ C * err) ∧
      (∑ j, |lo j|) ≤ 9 ∧ (∑ j, |hi j|) ≤ 9 ∧
      (∑ j, lo j * G j) ≤ excess n β p t w ∧ excess n β p t w ≤ (∑ j, hi j * G j) ∧
      |(∑ j, lo j * R j) - ref t w| ≤ C * err ∧ |(∑ j, hi j * R j) - ref t w| ≤ C * err

end SigmaModel
