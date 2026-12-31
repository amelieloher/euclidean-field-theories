module

public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Centered integer representatives (P2:L1027, L1080)

The bound used for the coordinate retraction is valid also on the plane.
It adapts the private lemma in SigmaModel/Proofs/Bg/Lattice/Paths/Geometry.lean.
-/

public section

namespace SigmaModel.CompactFold

/-- Centered reduction modulo a period cannot increase the absolute value. -/
theorem natAbs_valMinAbs_intCast_le {R : ℕ} (a : ℤ) :
    (a : ZMod R).valMinAbs.natAbs ≤ a.natAbs := by
  rcases eq_zero_or_neZero R with rfl | hR
  · rfl
  · exact ZMod.natAbs_min_of_le_div_two R _ _ (ZMod.coe_valMinAbs _)
      (ZMod.natAbs_valMinAbs_le _)

end SigmaModel.CompactFold
