module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8b.Zstep.Remainder
import Phi44.Proofs.S8b.Zstep.WindowBounds

/-! # The uniform Gaussian bounds needed for the mass projection -/

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Covariance decay bounds each site variance. -/
public theorem zstep_site_variance_le {C : ℝ} (hC : 0 ≤ C)
    {G : Matrix (TorusSite N) (TorusSite N) ℝ}
    (h : ∀ x y, |G x y| ≤ C / (1 + torusDist x y) ^ 2) (u : TorusSite N) :
    G u u ≤ C := by
  have hd : 0 ≤ torusDist u u := Real.sqrt_nonneg _
  exact (le_abs_self _).trans ((h u u).trans (div_le_self hC (one_le_pow₀ (by linarith))))

/-- Exponential decay at twice the row rate controls the weighted mass
kernel uniformly in the torus. -/
public theorem zstep_mass_row_le {r c C : ℝ} (hr : 0 < r) (hc : 2 * r ≤ c) (hC : 0 ≤ C)
    {T : Matrix (TorusSite N) (TorusSite N) ℝ}
    (h : ∀ x y, |T x y| ≤ C * Real.exp (-c * torusDist x y)) (x : TorusSite N) :
    ∑ y, Real.exp (r * torusDist x y) * |T x y| ≤ C * (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4 := by
  calc
    _ ≤ ∑ y, C * Real.exp (-r * torusDist x y) := by
      refine Finset.sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left (h x y) (Real.exp_nonneg _)).trans ?_
      rw [mul_left_comm, ← Real.exp_add]
      have hd : 0 ≤ torusDist x y := Real.sqrt_nonneg _
      have hh := mul_le_mul_of_nonneg_right hc hd
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hh])) hC
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (zstep_sum_exp_dist_le hr x) hC

/-- A decaying kernel is bounded by the two-site envelope at any smaller rate. -/
public theorem zstep_exp_to_env {r c : ℝ} (hrc : r ≤ c) (x y : TorusSite N) :
    Real.exp (-c * torusDist x y) ≤ env r 1 ![x, y] :=
  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrc) (Real.sqrt_nonneg _))).trans
    (zstep_exp_dist_le_env r x y)

/-- The stiffness shift of the undifferentiated step has both the quadratic
bound for the mass total and the linear bound for the remainder. -/
public theorem zstep_stiffness_budget {s g t K' C₀ C_A : ℝ} (_hg : 0 ≤ g) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hK' : 0 ≤ K') (hCA : 0 ≤ C_A) (hC₀ : 0 ≤ C₀) (hKg : K' * g ≤ 1)
    (hs : s ≤ C_A * (g ^ 2 + K' * g ^ 3) + C₀ * K' * t ^ 2 * g ^ 2) :
    s ≤ (2 * C_A + C₀ * K') * g ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_right hKg (sq_nonneg g)
  have h₂ := pow_le_pow_left₀ ht ht₁ 2
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C₀ * K' * g ^ 2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₁ hCA
  nlinarith only [hs, h₃, h₄]

end Phi44.Proofs
