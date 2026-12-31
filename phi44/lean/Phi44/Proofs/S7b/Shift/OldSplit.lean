module

public import Phi44.Defs.S7b.ConditionalLaw
import Mathlib.Logic.Equiv.Fin.Basic

/-! The two error terms and the deterministic contraction in the old
difference (paper lines 1626–1630). -/

public section

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs

variable {N N' : ℕ} [NeZero N]

/-- Coordinates of a matrix contraction as an iterated sum, with both
transfer factors outside the matrix entry. -/
theorem shift_matrix_contraction
    (A B : Matrix (TorusSite N) (TorusSite N') ℝ)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (y z : TorusSite N') :
    (Aᵀ * F * B) y z = ∑ x, ∑ x', A x y * B x' z * F x x' := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring

/-- The order-two tensor contraction is the matrix contraction with the
same column matrix on both sides. -/
theorem shift_contract_two
    (v : Matrix (TorusSite N) (TorusSite N') ℝ)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (y z : TorusSite N') :
    contract (fun _ => v) (fun xs => F (xs 0) (xs 1)) ![y, z] = (vᵀ * F * v) y z := by
  let e := finTwoArrowEquiv (TorusSite N)
  rw [shift_matrix_contraction]
  unfold contract
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  let g : TorusSite N × TorusSite N → ℝ := fun p => F p.1 p.2 * (v p.1 y * v p.2 z)
  change (∑ xs, g (e xs)) = _
  rw [Equiv.sum_comp e g, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by unfold g; ring

/-- Expansion using the full column in the first error term avoids a
separate term with two fluctuating columns. -/
theorem shift_old_integral_split {μ : Measure (TorusField N)}
    (J : TorusField N → Matrix (TorusSite N) (TorusSite N') ℝ)
    (v : Matrix (TorusSite N) (TorusSite N') ℝ)
    (F : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ) (y z : TorusSite N')
    (hleft : Integrable (fun φ => ((J φ - v)ᵀ * F φ * J φ) y z) μ)
    (hright : Integrable (fun φ => (vᵀ * F φ * (J φ - v)) y z) μ)
    (hmain : Integrable (fun φ => (vᵀ * F φ * v) y z) μ) :
    (∫ φ, ((J φ)ᵀ * F φ * J φ) y z ∂μ) =
      (∫ φ, ((J φ - v)ᵀ * F φ * J φ) y z ∂μ) +
      (∫ φ, (vᵀ * F φ * (J φ - v)) y z ∂μ) +
      ∫ φ, (vᵀ * F φ * v) y z ∂μ := by
  have hboth : Integrable (fun φ => ((J φ - v)ᵀ * F φ * J φ) y z +
      (vᵀ * F φ * (J φ - v)) y z) μ := hleft.add hright
  rw [← integral_add hleft hright, ← integral_add hboth hmain]
  apply integral_congr_ae
  filter_upwards with φ
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]
  ring

end Phi44.Proofs
