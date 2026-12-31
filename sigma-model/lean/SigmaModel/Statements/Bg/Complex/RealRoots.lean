module

public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Splits

/-!
# b.realroots

`u.s1415.initial` uses real-rootedness under `1 + c d/ds` for each sign of `c`
(L6424–L6426). `u.s1415.typreal` supplies zero-freeness in the upper half-plane
after fixing the other field in L6519–L6521. For derivatives in `u.s1415.cone`
(L6462–L6470), use Mathlib's `rootSet_derivative_subset_convexHull_rootSet` with the
real axis or the strictly negative real ray. Closure under locally uniform limits
is `Hurwitz.Stmt`, with conjugation for real polynomials.
-/

@[expose] public section

open Polynomial

namespace SigmaModel.Bg

/-- The input `c` is any real coefficient, including zero, and either sign is allowed.
Real-rootedness is stated at complex evaluations so that nonreal roots are detected. -/
def RealRoots.Stmt : Prop :=
  ∀ (p : ℝ[X]), p ≠ 0 → (∀ z : ℂ, aeval z p = 0 → z.im = 0) →
    ∀ c : ℝ, let q := p + C c * p.derivative
      q ≠ 0 ∧ ∀ z : ℂ, aeval z q = 0 → z.im = 0

/-- The log derivative has the sign used at L6521, also with complex coefficients.
At an off-axis point the sign is strict for a nonconstant real-rooted polynomial.
A constant has zero log derivative. -/
def LogDerivativeRoots.Stmt : Prop :=
  ∀ (p : ℂ[X]), p ≠ 0 →
    ((∀ w : ℂ, p.eval w = 0 → w.im ≤ 0) →
      ∀ z : ℂ, 0 ≤ z.im → p.eval z ≠ 0 →
        0 ≤ (-(p.derivative.eval z / p.eval z)).im) ∧
    ((∀ w : ℂ, p.eval w = 0 → w.im = 0) → 0 < p.natDegree →
      ∀ z : ℂ, z.im ≠ 0 → (p.derivative.eval z / p.eval z).im * z.im < 0)

end SigmaModel.Bg
