module

public import Phi44.Defs.S7.Reference

/-!
# The block Poincaré and the Sobolev–Hardy inequalities (`e.poincare`, `e.sobolev`), part of Proposition 7.1
-/

@[expose] public section

open scoped Matrix

namespace Phi44

/-- **`e.poincare` and `e.sobolev`** (paper lines 683 and 693, displayed in Step 4 of the proof of Proposition 7.1 and cited
by `p.convex` (line 891), `l.coercive` (lines 981–1012), `p.capacity` (line 1078) and `p.conditional` (lines 1267, 1273)).
Stated as a part of `p.reference` because later proofs cite them on their own.

Paper: (e.poincare) *for every field `f` at level `m < M`, `b⁻²|f|² ≤ ⟨f, (-Δ)f⟩ + 2|Tf|²*; (e.sobolev) *on a torus whose side
is at least `b`, for every site `x_0`, `|f|_4² + ∑_x f(x)²/(1 + |x - x_0|)² ≤ C ⟨f, (-Δ + b⁻²)f⟩`* with an absolute `C`.

Form of the Lean statement: `e.poincare` on the torus of side `b N'` (level `m < M`) for any `N' ≥ 1` and odd `b ≥ 3`;
`e.sobolev` for every `b ≥ 1` and every side `N ≥ b` (the paper needs sides `b N'`), `|f|_4² = (∑ f⁴)^{1/2}`. -/
def GaussianReference.inequalities.Stmt : Prop :=
  (∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ (N' : ℕ) [NeZero N'] (f : TorusField (b * N')),
    ((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2 ≤ f ⬝ᵥ (-laplacian (b * N') *ᵥ f) + 2 * ∑ y, (blockAvg b N' *ᵥ f) y ^ 2) ∧
  ∃ C > (0 : ℝ), ∀ (b : ℕ), 1 ≤ b → ∀ (N : ℕ) [NeZero N], b ≤ N → ∀ (x₀ : TorusSite N) (f : TorusField N),
    Real.sqrt (∑ x, f x ^ 4) + ∑ x, f x ^ 2 / (1 + torusDist x x₀) ^ 2 ≤
      C * (f ⬝ᵥ ((-laplacian N + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) *ᵥ f))

end Phi44
