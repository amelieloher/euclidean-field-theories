module

public import SigmaModel.Statements.Geom.Profile


/-! InsertionProfileChord, P2:L3961–3963, L3997. -/

public section

namespace SigmaModel

private theorem sq3 (v : Amb 3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

private theorem sq2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

theorem InsertionProfileChord.proof : InsertionProfileChord.Stmt := by
  intro t _ht x y hx hy q
  have pos : ∀ z : E2, (0 < t ∨ z ≠ 0) → z 0 ^ 2 + z 1 ^ 2 + t ^ 2 ≠ 0 := by
    intro z hz
    rw [← sq2]
    rcases hz with h | h
    · positivity
    · have := norm_pos_iff.2 h
      positivity
  have hX := pos x hx
  have hY := pos y hy
  constructor
  · have h : ‖q x‖ ^ 2 = 1 := by
      rw [sq3]
      simp only [q, insertionProfile, mul_one, ContinuousLinearEquiv.refl_apply,
        PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sq2]
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hX)]
      ring
    nlinarith [norm_nonneg (q x)]
  · have hX' : t ^ 2 + (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := by rwa [add_comm]
    have hY' : t ^ 2 + (y 0 ^ 2 + y 1 ^ 2) ≠ 0 := by rwa [add_comm]
    rw [sq3]
    simp only [q, insertionProfile, mul_one, ContinuousLinearEquiv.refl_apply, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sq2]
    generalize x 0 = a at *
    generalize x 1 = b at *
    generalize y 0 = c at *
    generalize y 1 = d at *
    field_simp
    ring

end SigmaModel
