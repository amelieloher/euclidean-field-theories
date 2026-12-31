module

public import SigmaModel.Defs.Spins

/-!
# Axial graph distance for the screening limit (L6616)


-/

public section

namespace SigmaModel.MassPlaneGeometry

/-- An axial separation of at most half the first period is its graph distance. -/
theorem siteDist_axis {T W k : ℕ} (hk : 2 * k ≤ T) :
    siteDist ((0, 0) : Site T W) (((k : ℤ) : ZMod T), 0) = k := by
  rcases eq_or_ne T 0 with rfl | hT
  · have : k = 0 := by omega
    subst k
    simp [siteDist]
  have : NeZero T := ⟨hT⟩
  unfold siteDist
  have h1 : (((0 : ℤ) : ZMod T) - ((k : ℤ) : ZMod T)) = -((k : ℤ) : ZMod T) := by simp
  have h2 : ((k : ℤ) : ZMod T).valMinAbs = (k : ℤ) := by
    rw [ZMod.valMinAbs_spec]
    constructor
    · rfl
    · constructor <;> omega
  simp only [Int.cast_zero] at h1
  simp only [h1, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, add_zero,
    ZMod.natAbs_valMinAbs_neg, h2]
  simp

end SigmaModel.MassPlaneGeometry
