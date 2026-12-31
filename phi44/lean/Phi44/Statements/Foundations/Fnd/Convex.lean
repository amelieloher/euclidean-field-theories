module

public import Phi44.Defs.S7b.HelfferSjostrand

/-!
# Background: the minimiser of a uniformly convex function (paper line 1412)

"By (S1), `H(φ) + ½|Tφ - φ'|²` is strictly convex, so `φ^⋆` is unique, and `f^⋆ = ∂H(φ^⋆)` equals `T*(φ' - Tφ^⋆)`" (paper
line 1412; `φ^⋆ = argmin` in `e.mode`, line 1405; also the transported mode at line 1575 and Section 8). The `argmin` is not
defined: statements quantify over the minimisers (`IsMode` of `Phi44.Defs.S7b.ModeShift`), and this statement gives
their existence and uniqueness. The Hessian bound is
`HessianGE` of `Phi44.Defs.S7b.HelfferSjostrand`, in the form `(S1)` gives it (`H'' + T*T ≥ c(-Δ + b⁻²) ≥ cb⁻²`).
-/

@[expose] public section

namespace Phi44

/-- Background (the minimiser of a uniformly convex function; paper lines 1405, 1412).

A `C²` function `W` on `ℝ^X` whose Hessian is at least `c > 0` at every point has exactly one minimiser, and a point is the
minimiser if and only if the derivative of `W` vanishes there. Difference of form: the paper says "strictly convex"; its
reason, (S1), gives the uniform bound used here, which also gives existence (coercivity). -/
def UniformlyConvex.minimizer.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (W : (X → ℝ) → ℝ) (c : ℝ), 0 < c → ContDiff ℝ 2 W → HessianGE c W →
    (∃! φ₀ : X → ℝ, ∀ φ, W φ₀ ≤ W φ) ∧ ∀ φ₀ : X → ℝ, (∀ φ, W φ₀ ≤ W φ) ↔ fderiv ℝ W φ₀ = 0

end Phi44
