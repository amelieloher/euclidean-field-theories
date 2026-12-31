module

public import Phi44.Proofs.P1.OU.ItoWiener
public import Phi44.Proofs.S1314.TorusRev.DriverLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Itô expansion for the finite torus Langevin equation

At paper line 4993 we apply the formula to a smooth time-dependent observable.
Time is included as one coordinate with drift one and noise zero. The
stochastic term is the almost-sure limit of the left dyadic sums. The
pathwise identification and joint initial-field and driver law transport
the formula from the Wiener product space to any solution.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

open TorusRev

variable {L : ℕ} [NeZero L]

/-- The torus noise operator on the time-augmented state space. -/
@[expose] public noncomputable def ouTorusItoNoise :
    TorusE L →L[ℝ] (ℝ × TorusE L) :=
  (0 : TorusE L →L[ℝ] ℝ).prod (√2 • ContinuousLinearMap.id ℝ (TorusE L))

/-- The classical drift of the time-augmented torus diffusion. -/
@[expose] public noncomputable def ouTorusItoDrift (m g : ℝ) (x : TorusE L) : ℝ × TorusE L :=
  (1, -torusForce L m g x)

end Phi44.Proofs
