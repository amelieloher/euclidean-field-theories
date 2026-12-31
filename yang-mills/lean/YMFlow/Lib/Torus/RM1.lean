module

public import YMFlow.Defs.Field
public import YMFlow.Defs.Lattice
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# YMFlow.Lib.Torus.RM1

Library subject `Torus`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Kcompare.Gauge`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow
variable {N : ℕ}

/-- The extension by zero, as a continuous linear map into the fields of a torus. -/
def ezL {L : ℕ+} (X : Finset (Link (Torus L))) : (X → Lie N) →L[ℝ] Field (Torus L) (Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := extendZero X
      map_add' := fun a b => by
        funext e; by_cases h : e ∈ X <;> simp [extendZero, h]
      map_smul' := fun c a => by
        funext e; by_cases h : e ∈ X <;> simp [extendZero, h] }

theorem ezL_apply {L : ℕ+} (X : Finset (Link (Torus L))) (a : X → Lie N) :
    ezL X a = extendZero X a := rfl

end YMFlow.Lib.Torus
