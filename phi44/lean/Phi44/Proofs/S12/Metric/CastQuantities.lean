module

public import Phi44.Defs.S12.Chain
public import Phi44.Defs.S7.Admissible

/-!
# Reindexing squared norms and curvature

Equal level indices give equal squared norms and curvature
evaluations. This is used when the spin link is removed from
the start of the chain.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- A cast followed by its inverse restores the original field. -/
public theorem metric_cast_cancel {N N' : ℕ} (h : N = N') (v : TorusField N) :
    castField h.symm (castField h v) = v := by
  subst N'
  rfl

/-- Squared Euclidean norms pass along an equality of sides. -/
public theorem metric_cast_square_norm {N N' : ℕ} [NeZero N] [NeZero N']
    (h : N = N') (v : TorusField N) :
    (∑ x, (castField h v) x ^ 2) = ∑ x, v x ^ 2 := by
  subst N'
  rfl

/-- The Hessian quadratic form is unchanged by the cast of the two
fields along an equality of level indices. -/
public theorem metric_cast_level_hessian (C : ObservationChain) {i j : ℕ} (h : i = j)
    (φ v : TorusField (C.side i)) :
    castField (congrArg C.side h) v ⬝ᵥ
      (hessian (C.H j) (castField (congrArg C.side h) φ) *ᵥ castField (congrArg C.side h) v) =
      v ⬝ᵥ (hessian (C.H i) φ *ᵥ v) := by
  subst j
  rfl

end Phi44.Proofs
