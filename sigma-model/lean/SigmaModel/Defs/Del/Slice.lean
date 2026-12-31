module

public import SigmaModel.Defs.Del.Costs

/-!
# l.del.balls (P2:L3927–3932)
The compact law on a fibre with a fixed exterior. No normalization is used: the
fibre measures integrate over the uniform exterior to the compact law.
-/

@[expose] public section

namespace SigmaModel.Del

open MeasureTheory Compact

noncomputable section

variable {R : ℕ} [NeZero R]

/-- The configuration with the values of s on P and of e outside P. -/
def glue (P : Finset (Site R R)) (e s : Spins R 3) : Spins R 3 := P.piecewise s e

/-- The compact density on the fibre over the exterior of e, outside P. -/
def sliceLaw (t : Tests) (b : ℝ) (U : Spins R 3 → ℝ) (P : Finset (Site R R))
    (e : Spins R 3) : Measure (Spins R 3) :=
  ((productUnif (Site R R) 3).map (glue P e)).withDensity fun q =>
    ENNReal.ofReal (compactWeight t b U q / compactZ t b U)

end
end SigmaModel.Del
