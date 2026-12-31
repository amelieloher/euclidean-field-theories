module

public import KPZ.Defs.Sec09a.Setting
import Mathlib.MeasureTheory.Function.Floor

/-! Measurability of the square index on dyadic planar meshes. -/

namespace KPZ

public theorem measurable_dyadic_squareIndex (i : ℕ) : Measurable (squareIndex (i : ℤ)) := by
  apply measurable_pi_iff.mpr
  intro j
  exact ((PiLp.continuous_apply 2 _ j).measurable.const_mul _).floor

end KPZ
