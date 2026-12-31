module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# b.trapezoid

`e.loc.det` uses this at L3138–L3145 with the smooth function
`2 arsinh (sin (π x))`. Its endpoint values are zero and its endpoint derivative
difference is `-4π`. The determinant multiplies the normalized error by the
area, so the normalized remainder must have order four.
-/

@[expose] public section

open scoped ContDiff Interval

namespace SigmaModel.Bg

/-- The absolute constant is universal. The fourth derivative bound is supplied by the
fixed smooth function in L3138. Endpoint derivatives are represented by ordinary
derivatives of a function smooth on the line. -/
def Trapezoid.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℝ → ℝ), ContDiff ℝ 4 f →
    ∀ B : ℝ, 0 ≤ B → (∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 4 f x| ≤ B) →
    ∀ N : ℕ, 0 < N →
      |trapezoidal_integral f N 0 1 - (∫ x in (0 : ℝ)..1, f x) -
        (deriv f 1 - deriv f 0) / (12 * (N : ℝ) ^ 2)| ≤ C * B / (N : ℝ) ^ 4

end SigmaModel.Bg
