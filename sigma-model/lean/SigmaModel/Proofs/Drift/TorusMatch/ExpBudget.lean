module

public import SigmaModel.Proofs.Tools.Place.Place
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential

/-!
# Polynomial volume factors in the cycle error, L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical

/-- Exponential decay absorbs any fixed power of a positive radius,
with half the original rate left in the estimate. -/
theorem absorb_power_exp (p : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 ≤ R →
      (1+R)^p * Real.exp (-a*R) ≤ K * Real.exp (-(a/2)*R) := by
  let b := a/2
  have hb : 0 < b := by dsimp [b]; positivity
  let K : ℝ := (p.factorial : ℝ) / b^p * Real.exp b
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro R hR
  have h := Real.pow_div_factorial_le_exp (x := b*(1+R)) (by positivity) p
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < p.factorial), mul_pow] at h
  have h' : (1+R)^p ≤ (p.factorial : ℝ)/b^p * Real.exp (b*(1+R)) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (pow_pos hb p)).mpr (by simpa only [mul_comm] using h)
  calc
    _ ≤ ((p.factorial : ℝ)/b^p * Real.exp (b*(1+R))) * Real.exp (-a*R) :=
      mul_le_mul_of_nonneg_right h' (Real.exp_nonneg _)
    _ = K * (Real.exp (b*R) * Real.exp (-a*R)) := by
      unfold K
      rw [show b*(1+R) = b+b*R by ring,Real.exp_add]
      ring
    _ = _ := by
      rw [← Real.exp_add, show b*R + -a*R = -(a/2)*R by dsimp [b]; ring]

/-- The cardinality of a plane ball is a quadratic polynomial budget. -/
theorem ball_card_real (y : Lattice) {R : ℝ} (hR : 0 ≤ R) :
    ((planeBall y R).card : ℝ) ≤ 9*(1+R)^2 := by
  have h := Tools.planeBall_card y R
  have h' : ((planeBall y R).card : ℝ) ≤ (2*(⌈R⌉₊ : ℝ)+1)^2 := by exact_mod_cast h
  have hceil : (⌈R⌉₊ : ℝ) < R+1 := Nat.ceil_lt_add_one hR
  calc
    _ ≤ (2*R+3)^2 := h'.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    _ ≤ _ := by nlinarith

/-- The carrier bound for a radius scaled by a fixed block side. -/
theorem scaled_ball_card (y : Lattice) (L : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    1+(Fintype.card (planeBall y ((L+1)*R)) : ℝ) ≤
      (1+9*(L+1 : ℝ)^2)*(1+R)^2 := by
  rw [Fintype.card_coe]
  have h := ball_card_real y (show 0 ≤ (L+1 : ℝ)*R by positivity)
  have hle : 1+(L+1 : ℝ)*R ≤ (L+1 : ℝ)*(1+R) := by nlinarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(L+1 : ℝ)*R) hle 2
  calc
    _ ≤ 1 + 9*((L+1 : ℝ)*(1+R))^2 := by
      exact add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_left hp (by norm_num)))
    _ ≤ _ := by
      rw [mul_pow]
      nlinarith [sq_nonneg (L+1 : ℝ)]

end SigmaModel.DriftTorusMatch
