module

public import SigmaModel.Statements.Bg.Lattice.MatrixLipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Pair norm

`PairNorm.proof` gives the product bound used at L6788–L6791 and L6845–L6857.
Adapted from work of the sigma-model author.

-/

public section

namespace SigmaModel.Bg

theorem PairNorm.proof : PairNorm.Stmt := by
  intro A _ ρ hρ x y
  have h : (x * y).1 - (x * y).2 = (x.1 - x.2) * y.1 + x.2 * (y.1 - y.2) := by
    simp only [Prod.fst_mul, Prod.snd_mul]
    noncomm_ring
  have h1 : ‖(x * y).1 - (x * y).2‖ ≤
      ‖x.1 - x.2‖ * max ‖y.1‖ ‖y.2‖ + max ‖x.1‖ ‖x.2‖ * ‖y.1 - y.2‖ := by
    rw [h]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
      ((norm_mul_le _ _).trans ?_))
    · gcongr
      exact le_max_left _ _
    · gcongr
      exact le_max_right _ _
  have h2 : max ‖(x * y).1‖ ‖(x * y).2‖ ≤ max ‖x.1‖ ‖x.2‖ * max ‖y.1‖ ‖y.2‖ :=
    max_le ((norm_mul_le _ _).trans (by gcongr <;> exact le_max_left _ _))
      ((norm_mul_le _ _).trans (by gcongr <;> exact le_max_right _ _))
  have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ.le)
  have h4 : 0 ≤ (ρ⁻¹ * ‖x.1 - x.2‖) * (ρ⁻¹ * ‖y.1 - y.2‖) := by positivity
  unfold pairNorm
  nlinarith

end SigmaModel.Bg
