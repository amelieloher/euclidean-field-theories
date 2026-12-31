module

public import Mathlib.Analysis.Convex.Deriv

/-!
# b.convex-line

`x.s16.uV` supplies convexity and the finite limiting slope at L7132–L7137.
For the equicontinuity and limit in `e.count.limit` (L7125–L7130) use Mathlib
`ConvexOn.lipschitzOnWith_of_abs_le` and `isClosed_setOfPred_convexOn`.
For the backward chord in `t.count.trace/doubling` (L7257) use
`ConvexOn.slope_le_deriv` from Mathlib's convex derivative API.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace SigmaModel.Bg

/-- The input slope `s` is the limit of the ratio at infinity. Subtracting this linear
term leaves an antitone function. The case `s = 0` gives the sublinear conclusion. -/
def ConvexLine.Stmt : Prop :=
  ∀ (a s : ℝ) (f : ℝ → ℝ), ConvexOn ℝ (Ioi a) f →
    Tendsto (fun x => f x / x) atTop (𝓝 s) →
    AntitoneOn (fun x => f x - x * s) (Ioi a)

end SigmaModel.Bg
