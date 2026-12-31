module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds


/-!
# Quadratic bounds for the walk dispersion
-/

open Finset

variable {d : ℕ}

namespace Phi44.Proofs

/-- The dispersion `ω` on real angular waves at paper line 171.
The sine-squared formula gives the same function as the manuscript's cosine formula. -/
@[expose] public noncomputable def walkDispersion (θ : Fin d → ℝ) : ℝ :=
  4 * ∑ i, Real.sin (θ i / 2) ^ 2

/-- The dispersion written in the cosine convention of the manuscript. -/
public theorem walkDispersion_eq_sum_cos (θ : Fin d → ℝ) :
    walkDispersion θ = 2 * ∑ i, (1 - Real.cos (θ i)) := by
  rw [walkDispersion, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Real.cos (θ i) = Real.cos (2 * (θ i / 2)) by congr 1; ring,
    Real.cos_two_mul_eq_one_sub]
  ring

/-- The shared dispersion is nonnegative at every angular wave. -/
public theorem walkDispersion_nonneg (θ : Fin d → ℝ) : 0 ≤ walkDispersion θ :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The dispersion bounds the squared wave norm from below on the closed Brillouin box. -/
public theorem mul_sum_sq_le_walkDispersion (θ : Fin d → ℝ) (hθ : ∀ i, |θ i| ≤ Real.pi) :
    (4 / Real.pi ^ 2) * (∑ i, θ i ^ 2) ≤ walkDispersion θ := by
  rw [walkDispersion, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := Real.cos_le_one_sub_mul_cos_sq (hθ i)
  rw [show θ i = 2 * (θ i / 2) by ring, Real.cos_two_mul_eq_one_sub] at h
  calc
    _ = 2 * (2 / Real.pi ^ 2 * (2 * (θ i / 2)) ^ 2) := by ring
    _ ≤ _ := by linarith only [h]

/-- The dispersion is bounded by the squared wave norm at every angular wave. -/
public theorem walkDispersion_le_sum_sq (θ : Fin d → ℝ) : walkDispersion θ ≤ ∑ i, θ i ^ 2 := by
  rw [walkDispersion, mul_sum]
  exact sum_le_sum fun i _ => by linarith only [Real.sin_sq_le_sq (x := θ i / 2)]

/-- The dispersion is strictly positive off zero in the closed Brillouin box. -/
public theorem walkDispersion_pos (θ : Fin d → ℝ) (hθ : ∀ i, |θ i| ≤ Real.pi) (hne : θ ≠ 0) :
    0 < walkDispersion θ := by
  have hsum : 0 < ∑ i, θ i ^ 2 := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => sq_nonneg (θ i)) ?_
    intro h
    apply hne
    funext i
    exact sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (θ j)).mp h.symm i (mem_univ i))
  exact (mul_pos (by positivity) hsum).trans_le (mul_sum_sq_le_walkDispersion θ hθ)

end Phi44.Proofs
