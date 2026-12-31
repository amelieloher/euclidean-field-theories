module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Init
import Mathlib.Data.Finset.Range

/-!
# Inhomogeneous propagation of the weighted rows

The finite expansion at paper lines 4284–4288 applies the transfer from
each injection level directly to the final level.
-/

namespace Phi44.Proofs.Average

variable (E : ℕ → Type*) [∀ n, AddCommMonoid (E n)]
variable (T : ∀ n, E n →+ E (n + 1))

/-- The product of links from a given initial level to a later level. -/
@[expose] public def propagate (i n : ℕ) (h : i ≤ n) : E i →+ E n :=
  Nat.leRecOn h (fun {k} A => (T k).comp A) (AddMonoidHom.id _)

end Phi44.Proofs.Average
