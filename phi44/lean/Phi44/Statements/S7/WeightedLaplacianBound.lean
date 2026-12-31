module

public import Phi44.Defs.S7.Admissible

/-!
# The weighted Laplacian is bounded by the Laplacian (`e.deltaw`), part of Proposition 7.4
-/

@[expose] public section

open scoped Matrix

namespace Phi44

/-- **`e.deltaw`** (paper line 886, in the proof of Proposition 7.4, cited by `l.coercive` (line 985) and `p.capacity`
(lines 1098, 1133)). Stated as a part of `p.convex` because later proofs cite it on their own.

Paper: *writing `f(x) - f(y)` as a sum of `|x - y|_1` differences along a path of a fixed shape gives
`⟨f, (-Δ_w)f⟩ ≤ ∑_z e^{-ϱ|z|} ∑_x (f(x+z) - f(x))² ≤ C_ϱ ⟨f, (-Δ)f⟩` with `C_ϱ = ∑_z e^{-ϱ|z|}|z|_1²`* (for a weight `w`).

Form of the Lean statement: we state the outer inequality, with a constant `C_ϱ` depending only on `ϱ > 0` (not on the torus);
the middle sum is a step of the proof. -/
def BoundsAtEveryField.deltaw.Stmt : Prop :=
  ∀ ϱ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (w f : TorusField N), IsWeight w →
    -(f ⬝ᵥ (weightedLaplacian ϱ w *ᵥ f)) ≤ C * (f ⬝ᵥ (-laplacian N *ᵥ f))

end Phi44
