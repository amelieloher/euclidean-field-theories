module

public import YMFlow.M1.Proofs.PolyZero.Asymp

/-!
# PolyZero, helper: the explicit totals are eventually below `α^{-1/2+ε₁}`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open Filter

theorem total_small (nA Cf Cg C₁ cs1 cs2 ν ε₁ D : ℝ) (d : ℕ) (hnA : 0 ≤ nA) (hCf : 0 ≤ Cf)
    (hCg : 0 ≤ Cg) (hC₁ : 0 ≤ C₁) (hc2 : 0 ≤ cs2) (hν : 0 < ν) (hε : 0 < ε₁)
    (hD : 6 ≤ D) :
    ∀ᶠ x : ℝ in atTop,
      nA * (Cf * x ^ ((2 * D + 8) * (d : ℝ)) * (3 * cs1) * Real.exp (x * (-(1 / 2) + ε₁ / 2))) +
      nA * ((2 * x ^ (2 * D + 7) + C₁ * x ^ D + C₁) *
        (Cf * x ^ ((2 * D + 8) * (d : ℝ)) * Real.exp (-(ν / 4) * x ^ 5) * (3 * cs2))) +
      (Cg * (1 + x ^ D) ^ d) * Real.exp (x ^ D - x ^ (D + 1)) ≤
        Real.exp (x * (-(1 / 2) + ε₁)) := by
  filter_upwards [asymp_near ε₁ (nA * Cf * (3 * cs1)) ((2 * D + 8) * (d : ℝ)) hε,
    asymp_far ν (nA * (2 + 2 * C₁) * Cf * (3 * cs2)) (2 * D + 7 + (2 * D + 8) * (d : ℝ)) hν,
    asymp_one D (Cg * 2 ^ d) (D * (d : ℝ)) hD, eventually_ge_atTop (1 : ℝ)] with x h1 h2 h3 hx
  have hx0 : 0 < x := by linarith
  have hE : Real.exp (x * (-(1 / 2) + ε₁)) =
      Real.exp (x * (-(1 / 2) + ε₁ / 2)) * Real.exp (ε₁ / 2 * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE2 : Real.exp (-(1 / 2) * x) ≤ Real.exp (x * (-(1 / 2) + ε₁)) :=
    Real.exp_le_exp.2 (by nlinarith)
  -- near
  have hT1 : nA * (Cf * x ^ ((2 * D + 8) * (d : ℝ)) * (3 * cs1) *
      Real.exp (x * (-(1 / 2) + ε₁ / 2))) ≤ 1 / 3 * Real.exp (x * (-(1 / 2) + ε₁)) := by
    have hB := Real.exp_pos (x * (-(1 / 2) + ε₁ / 2))
    have hexp : Real.exp (-(ε₁ / 2) * x) * Real.exp (ε₁ / 2 * x) = 1 := by
      rw [← Real.exp_add]; simp
    calc nA * (Cf * x ^ ((2 * D + 8) * (d : ℝ)) * (3 * cs1) * Real.exp (x * (-(1 / 2) + ε₁ / 2)))
        = (nA * Cf * (3 * cs1) * x ^ ((2 * D + 8) * (d : ℝ)) * Real.exp (-(ε₁ / 2) * x)) *
          (Real.exp (x * (-(1 / 2) + ε₁ / 2)) * Real.exp (ε₁ / 2 * x)) := by
            have : nA * Cf * (3 * cs1) * x ^ ((2 * D + 8) * (d : ℝ)) * Real.exp (-(ε₁ / 2) * x) *
                (Real.exp (x * (-(1 / 2) + ε₁ / 2)) * Real.exp (ε₁ / 2 * x)) =
                nA * Cf * (3 * cs1) * x ^ ((2 * D + 8) * (d : ℝ)) *
                  Real.exp (x * (-(1 / 2) + ε₁ / 2)) *
                (Real.exp (-(ε₁ / 2) * x) * Real.exp (ε₁ / 2 * x)) := by ring
            rw [this, hexp]; ring
      _ ≤ 1 / 3 * Real.exp (x * (-(1 / 2) + ε₁)) := by
          rw [← hE]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- far
  have hW : 2 * x ^ (2 * D + 7) + C₁ * x ^ D + C₁ ≤ (2 + 2 * C₁) * x ^ (2 * D + 7) := by
    have a1 : x ^ D ≤ x ^ (2 * D + 7) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have a2 : 1 ≤ x ^ (2 * D + 7) := Real.one_le_rpow hx (by linarith)
    nlinarith
  have hxq : x ^ (2 * D + 7 + (2 * D + 8) * (d : ℝ)) =
      x ^ (2 * D + 7) * x ^ ((2 * D + 8) * (d : ℝ)) := Real.rpow_add hx0 _ _
  have hT2 : nA * ((2 * x ^ (2 * D + 7) + C₁ * x ^ D + C₁) *
      (Cf * x ^ ((2 * D + 8) * (d : ℝ)) * Real.exp (-(ν / 4) * x ^ 5) * (3 * cs2))) ≤
        1 / 3 * Real.exp (x * (-(1 / 2) + ε₁)) := by
    have hrest : 0 ≤ Cf * x ^ ((2 * D + 8) * (d : ℝ)) * Real.exp (-(ν / 4) * x ^ 5) * (3 * cs2) :=
      by have := Real.rpow_nonneg hx0.le ((2 * D + 8) * (d : ℝ)); positivity
    calc _ ≤ nA * (((2 + 2 * C₁) * x ^ (2 * D + 7)) *
        (Cf * x ^ ((2 * D + 8) * (d : ℝ)) * Real.exp (-(ν / 4) * x ^ 5) * (3 * cs2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW hrest) hnA
      _ = nA * (2 + 2 * C₁) * Cf * (3 * cs2) *
          x ^ (2 * D + 7 + (2 * D + 8) * (d : ℝ)) * Real.exp (-(ν / 4) * x ^ 5) := by
          rw [hxq]; ring
      _ ≤ 1 / 3 * Real.exp (-(1 / 2) * x) := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left hE2 (by norm_num)
  -- one
  have hT3 : (Cg * (1 + x ^ D) ^ d) * Real.exp (x ^ D - x ^ (D + 1)) ≤
      1 / 3 * Real.exp (x * (-(1 / 2) + ε₁)) := by
    have hxD : 1 ≤ x ^ D := Real.one_le_rpow hx (by linarith)
    have hpow : (1 + x ^ D) ^ d ≤ 2 ^ d * x ^ (D * (d : ℝ)) := by
      have : x ^ (D * (d : ℝ)) = (x ^ D) ^ d := by
        rw [Real.rpow_mul hx0.le, Real.rpow_natCast]
      rw [this, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) d
    calc (Cg * (1 + x ^ D) ^ d) * Real.exp (x ^ D - x ^ (D + 1))
        ≤ (Cg * (2 ^ d * x ^ (D * (d : ℝ)))) * Real.exp (x ^ D - x ^ (D + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCg) (Real.exp_pos _).le
      _ = Cg * 2 ^ d * x ^ (D * (d : ℝ)) * Real.exp (x ^ D - x ^ (D + 1)) := by ring
      _ ≤ 1 / 3 * Real.exp (-(1 / 2) * x) := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left hE2 (by norm_num)
  linarith

end YMFlow.M1.PolyZero
