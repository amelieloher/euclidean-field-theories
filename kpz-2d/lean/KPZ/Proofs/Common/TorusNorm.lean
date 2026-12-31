module

public import KPZ.Defs.Plane

/-!
# Bounds on the planar norm

A coordinate bound gives an upper bound on the Euclidean norm.
-/

public section

open scoped ENNReal

namespace KPZ

/-- A plane vector with coordinates bounded by a has norm at most twice a. -/
theorem norm_le_two_mul {x : Plane} {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ i, |x i| ≤ a) : ‖x‖ ≤ 2 * a := by
  have hsq i : (x i) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
  have he := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at he
  nlinarith [hsq (0 : Fin 2), hsq (1 : Fin 2), norm_nonneg x]

end KPZ
