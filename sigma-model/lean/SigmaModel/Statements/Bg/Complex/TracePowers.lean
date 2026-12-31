module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# b.trace-powers

In `l.count.slope/continuation` (L7163–L7185) the row transfer supplies
summability at exponent one and the commuting translation supplies phases of norm one.
Null eigenvalues contribute zero. The survey proof is in `s16/Slit.lean`,
`S16.norm_trPow_le` and `S16.differentiableOn_trPow`, with exponent two there.
-/

@[expose] public section

open scoped BigOperators

namespace SigmaModel.Bg

/-- The input threshold `b` is any positive summable power for the given spectrum. The
upper bound has factor one, uniformly in the index type and the phase. -/
def TracePowers.Stmt : Prop :=
  ∀ {ι : Type*} (b : ℝ) (ev : ι → ℝ) (phase : ι → ℂ), 0 < b →
    (∀ i, 0 ≤ ev i ∧ ev i ≤ 1) → Summable (fun i => (ev i) ^ b) →
    (∀ i, ‖phase i‖ ≤ 1) →
    let term := fun (z : ℂ) i => ((ev i : ℂ) ^ z) * phase i
    DifferentiableOn ℂ (fun z => ∑' i, term z i) {z | b < z.re} ∧
    ∀ z : ℂ, b ≤ z.re →
      Summable (fun i => (ev i) ^ z.re) ∧
      Summable (fun i => ‖term z i‖) ∧
      ‖∑' i, term z i‖ ≤ ∑' i, (ev i) ^ z.re

end SigmaModel.Bg
