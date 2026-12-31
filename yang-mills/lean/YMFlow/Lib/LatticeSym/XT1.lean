module

public import YMFlow.Defs.Lattice

/-!
# YMFlow.Lib.LatticeSym.XT1

Library subject `LatticeSym`: a declaration held by two M3 proofs, copied here from one of them unchanged except for its
name and namespace. Sources:

- `YMFlow.M3.Proofs.Compare.Ker` (`coarse_inj`, the canonical copy)
- `YMFlow.M3.Proofs.Ends.Gh3` (`coarseZ_inj`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.LatticeSym

open YMFlow

/-- The coarse embedding `y ↦ b y` of `ℤ⁴` is injective for `b > 0`. -/
theorem coarseZ_inj {b : ℕ} (hb : 0 < b) : Function.Injective (coarseZ b) := fun x y h => funext fun i => by
  have := congrFun h i
  simp only [coarseZ] at this
  exact mul_left_cancel₀ (by exact_mod_cast hb.ne') this

end YMFlow.Lib.LatticeSym
