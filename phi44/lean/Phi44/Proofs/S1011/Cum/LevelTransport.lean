module

public import Phi44.Defs.S1011.Chains
public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8a.Coords

/-!
# Transport to the common side of a link

Energy regularity, derivative bounds and Gaussian averages are invariant
when the same torus side is written in the native link form.
-/

public section

open MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs.Cum

variable {N P : ℕ} [NeZero N] [NeZero P]

theorem transport_deriv_bound (e : N = P) {H : TorusField N → ℝ} {r : ℝ} {k : ℕ} {a : ℝ}
    (h : DerivBound r k H a) : DerivBound r k (transportEnergy e H) a := by
  subst P
  exact h

omit [NeZero N] in
theorem transport_energy_difference (e : N = P) (H K : TorusField N → ℝ) :
    transportEnergy e (fun x => H x - K x) = fun x => transportEnergy e H x - transportEnergy e K x := by
  subst P
  rfl

end Phi44.Proofs.Cum
