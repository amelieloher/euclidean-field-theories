module

public import Phi44.Proofs.P1.Couple.BlockPrecision
import Mathlib.Algebra.Order.Star.Real

/-! The covariance upper bounds for the ordinary and terminal links
in paper line 3320. -/

namespace Phi44.Proofs

open Matrix

/-- At a block link, the actual covariance is bounded uniformly once the
precision error is less than half the block Poincaré gap. -/
public theorem coupling_block_covariance_bound {b N : ℕ} [NeZero b] [NeZero N]
    (ho : Odd b) (P R : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (hP : P.PosDef)
    {c t E : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hR : FormLE (c • (-laplacian (b * N) + t • (1 : Matrix _ _ ℝ))) R)
    (hPR : FormLE (R - E • (1 : Matrix (TorusSite (b * N)) _ ℝ)) P)
    (hE : E ≤ (min c (1 / 2) * ((b : ℝ) ^ 2)⁻¹) / 2) :
    let T := blockAvg b N
    let d := min c (1 / 2) * ((b : ℝ) ^ 2)⁻¹
    FormLE (P + Tᵀ * T)⁻¹ ((d / 2)⁻¹ • (1 : Matrix (TorusSite (b * N)) _ ℝ)) := by
  intro T d
  have hd : 0 < d := mul_pos (lt_min hc (by norm_num)) (by have := NeZero.pos b; positivity)
  have hQ : (Tᵀ * T).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      ((Matrix.PosSemidef.one : (1 : Matrix (TorusSite N) (TorusSite N) ℝ).PosSemidef).conjTranspose_mul_mul_same T)
  have hb : FormLE ((R + Tᵀ * T) - E • (1 : Matrix (TorusSite (b * N)) _ ℝ)) (P + Tᵀ * T) := by
    intro v
    have hh := hPR v
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add] at hh ⊢
    linarith only [hh]
  exact coupling_inverse_form_le _ (hP.add_posSemidef hQ) (half_pos hd)
    (coupling_precision_small_perturbation _ _ hE (coupling_reference_block_precision ho R hc ht hR) hb)

/-- At the terminal link use the positive last mass in place of the block
Poincaré gap. -/
public theorem coupling_terminal_covariance_bound {N : ℕ} [NeZero N]
    (P R : Matrix (TorusSite N) (TorusSite N) ℝ) (hP : P.PosDef)
    {c t E : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hR : FormLE (c • (-laplacian N + t • (1 : Matrix _ _ ℝ))) R)
    (hPR : FormLE (R - E • (1 : Matrix (TorusSite N) _ ℝ)) P)
    (hE : E ≤ c * t / 2) :
    FormLE P⁻¹ (((c * t) / 2)⁻¹ • (1 : Matrix (TorusSite N) _ ℝ)) :=
  coupling_inverse_form_le _ hP (half_pos (mul_pos hc ht))
    (coupling_precision_small_perturbation _ _ hE (coupling_reference_terminal_precision R hc hR) hPR)

end Phi44.Proofs
