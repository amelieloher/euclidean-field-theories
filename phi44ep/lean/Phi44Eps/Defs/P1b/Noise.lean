module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# White noise on `[0,∞) × X` as independent Brownian motions (paper, Theorem F, lines 357–363)

"Let `ξ` be a white noise on `[0,∞) × ℤ³` which is independent of `φ(0,·)`." The noise enters the paper only through the
equation `∂ₜφ = … + √2 ξ`, that is, through its integrals in time `W x t = ξ([0,t] × {x})`. These are independent standard
Brownian motions, one for every site, and conversely independent Brownian motions determine a white noise. So the white noise
is encoded by the family `W : X → ℝ≥0 → Ω → ℝ`. The index set `X` is arbitrary: `ℤ³`, a torus, or any finite set.

`ProbabilityTheory.IsBrownianReal` (Mathlib) contains the finite-dimensional laws and the almost sure continuity of the paths.
Independence is that of the paths `t ↦ W x t`, as random elements of `ℝ≥0 → ℝ` with the product σ-algebra.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Phi44Eps

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- `W` is a white noise on `[0,∞) × X`, integrated in time (line 357): the processes `W x`, `x ∈ X`, are independent standard
Brownian motions, and `W x t = ξ([0,t] × {x})`. -/
structure IsSiteNoise (W : X → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  brownian : ∀ x, IsBrownianReal (W x) P
  indep : iIndepFun (fun x ω t => W x t ω) P

/-- The noise as one random element `ω ↦ (x ↦ t ↦ W x t ω)`. "Independent of the noise" (line 357) means independent of it. -/
def noisePath (W : X → ℝ≥0 → Ω → ℝ) (ω : Ω) : X → ℝ≥0 → ℝ :=
  fun x t => W x t ω

end Phi44Eps
