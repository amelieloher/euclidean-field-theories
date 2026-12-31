module

public import SigmaModel.Statements.Bg.Gauss.Basic
public import Mathlib.Analysis.Calculus.Taylor

/-!
# b.taylor-jets

`x.s67.algebra` and `l.step.restore/moments` supply joint smoothness and mixed
derivative bounds on the cutoff segment from zero to `g`, with eight output
derivatives (L1899–L1934, L2026–L2038, L2057–L2061). For terms divided by powers of
`g`, the estimate applies to the numerator with the corresponding higher Taylor
order. `u.s89.expand` supplies the analogous bounds after holding the translated
Gaussian variable fixed (L3472–L3487). The chart values lie in complete spaces.
Mathlib's
`taylor_integral_remainder` gives the reciprocal factorial after integration.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace SigmaModel.Bg

/-- `p` is the positive remainder order, `r` the spatial jet order, and `B` the
given bound for the spatial jet of the (p)-th parameter derivative. The remainder
constant is exactly the reciprocal factorial. -/
def TaylorJets.Stmt : Prop :=
  ∀ {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (F : ℝ → V → W) (p r : ℕ) (g : ℝ) (x : V) (B : ℝ),
    0 < p → 0 ≤ g → 0 ≤ B →
    (∀ t ∈ Icc 0 g, ContDiffAt ℝ (p + r : ℕ) (Function.uncurry F) (t, x)) →
    (∀ t ∈ Icc 0 g, jetNorm r (fun y => iteratedDeriv p (fun u => F u y) t) x ≤ B) →
    jetNorm r (fun y => F g y - ∑ k ∈ Finset.range p,
      (g ^ k / (k.factorial : ℝ)) • iteratedDeriv k (fun u => F u y) 0) x
      ≤ B * g ^ p / (p.factorial : ℝ)

end SigmaModel.Bg
