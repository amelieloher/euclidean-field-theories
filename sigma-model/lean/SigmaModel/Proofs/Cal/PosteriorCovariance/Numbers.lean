module

public import Mathlib.Analysis.Complex.Exponential

/-!
# The depth sum of the reverse iteration
For `CalPosteriorCovariance`, P2:L4705: at depth `d` the growth `(1+d)^P L^(2dP) (1+s)^(2P)` is
beaten by `exp (-c s 3^d)`, leaving a geometric factor in the depth and an exponential in `s`.
-/

public section

namespace SigmaModel.CalPosteriorCovariance

private theorem exp_neg_le_factorial_div {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp (-x) ≤ n.factorial / x ^ n := by
  have h := Real.pow_div_factorial_le_exp x hx.le n
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hx n), inv_mul_le_iff₀ (Real.exp_pos x)]
  rwa [div_le_iff₀ (by positivity)] at h

/-- Growth at depth `d` against the decay at the radius `s 3^d`. -/
theorem depth_bound {c : ℝ} (hc : 0 < c) (P L : ℕ) (hL : 1 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 1 ≤ s → ∀ d : ℕ,
      (1 + (d : ℝ)) ^ P * ((L : ℝ) ^ (2 * d)) ^ P * (1 + s) ^ (2 * P) *
          Real.exp (-c * (s * 3 ^ d)) ≤ K * (1 / 2) ^ d * Real.exp (-(c / 4) * s) := by
  set M : ℝ := 2 ^ P * (L : ℝ) ^ (2 * P) with hM
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hM0 : 0 < M := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * M) (show (1 : ℝ) < 3 by norm_num)
  set K₁ : ℝ := (2 * P).factorial * (4 / c) ^ (2 * P) * Real.exp (c / 4) with hK₁
  set K₂ : ℝ := n.factorial * (2 / c) ^ n with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨K₁ * K₂, mul_pos hK₁0 hK₂0, fun s hs d => ?_⟩
  have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have split : Real.exp (-c * (s * 3 ^ d)) ≤ Real.exp (-(c / 4) * s) *
      Real.exp (-(c / 4 * s)) * Real.exp (-(c / 2 * 3 ^ d)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have a : s ≤ s * 3 ^ d := le_mul_of_one_le_right (by linarith) h3
    have b : (3 : ℝ) ^ d ≤ s * 3 ^ d := le_mul_of_one_le_left (by positivity) hs
    have := mul_le_mul_of_nonneg_left a (show 0 ≤ c / 2 by positivity)
    have := mul_le_mul_of_nonneg_left b (show 0 ≤ c / 2 by positivity)
    linarith
  have first : (1 + s) ^ (2 * P) * Real.exp (-(c / 4 * s)) ≤ K₁ := by
    have h := Real.pow_div_factorial_le_exp (c / 4 * (1 + s)) (by positivity) (2 * P)
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    have e : Real.exp (c / 4 * (1 + s)) = Real.exp (c / 4) * Real.exp (c / 4 * s) := by
      rw [← Real.exp_add]
      ring_nf
    have i : (4 / c) ^ (2 * P) * (c / 4) ^ (2 * P) = 1 := by
      rw [← mul_pow, show 4 / c * (c / 4) = 1 by field_simp, one_pow]
    have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (4 / c) ^ (2 * P) by positivity)
    rw [← mul_assoc, i, one_mul, e] at h'
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), hK₁]
    exact h'.trans (le_of_eq (by ring))
  have second : (1 + (d : ℝ)) ^ P * ((L : ℝ) ^ (2 * d)) ^ P * Real.exp (-(c / 2 * 3 ^ d)) ≤
      K₂ * (1 / 2) ^ d := by
    have hd : (1 + (d : ℝ)) ≤ 2 ^ d := by
      have h : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
      rw [add_comm]
      exact_mod_cast h
    have g : (1 + (d : ℝ)) ^ P * ((L : ℝ) ^ (2 * d)) ^ P ≤ M ^ d := by
      have e : M ^ d = ((2 : ℝ) ^ d) ^ P * ((L : ℝ) ^ (2 * d)) ^ P := by
        rw [hM, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd P) (by positivity)
    have x : Real.exp (-(c / 2 * 3 ^ d)) ≤ K₂ / (2 * M) ^ d := by
      refine (exp_neg_le_factorial_div (by positivity) n).trans ?_
      have e : (n.factorial : ℝ) / (c / 2 * 3 ^ d) ^ n = K₂ / ((3 : ℝ) ^ n) ^ d := by
        rw [hK₂, mul_pow, ← pow_mul, ← pow_mul, mul_comm d n, div_pow, div_pow]
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_left hK₂0.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hn.le d)
    refine (mul_le_mul g x (Real.exp_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have e : (2 * M) ^ d = 2 ^ d * M ^ d := mul_pow 2 M d
    have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
    have h4 : M ^ d ≠ 0 := by positivity
    rw [e, div_pow, one_pow]
    field_simp
  calc (1 + (d : ℝ)) ^ P * ((L : ℝ) ^ (2 * d)) ^ P * (1 + s) ^ (2 * P) *
        Real.exp (-c * (s * 3 ^ d))
      ≤ (1 + (d : ℝ)) ^ P * ((L : ℝ) ^ (2 * d)) ^ P * (1 + s) ^ (2 * P) *
          (Real.exp (-(c / 4) * s) * Real.exp (-(c / 4 * s)) *
            Real.exp (-(c / 2 * 3 ^ d))) :=
        mul_le_mul_of_nonneg_left split (by positivity)
    _ = ((1 + s) ^ (2 * P) * Real.exp (-(c / 4 * s))) *
          ((1 + (d : ℝ)) ^ P * ((L : ℝ) ^ (2 * d)) ^ P * Real.exp (-(c / 2 * 3 ^ d))) *
          Real.exp (-(c / 4) * s) := by ring
    _ ≤ K₁ * (K₂ * (1 / 2) ^ d) * Real.exp (-(c / 4) * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul first second (by positivity) hK₁0.le)
          (Real.exp_nonneg _)
    _ = K₁ * K₂ * (1 / 2) ^ d * Real.exp (-(c / 4) * s) := by ring

end SigmaModel.CalPosteriorCovariance
