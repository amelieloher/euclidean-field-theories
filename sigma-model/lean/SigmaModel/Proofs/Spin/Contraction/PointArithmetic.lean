module

public import SigmaModel.Proofs.Spin.Contraction.PointDerivative

/-!
# Numerical combination of the realized derivative bounds
L3462–L3470. Separate the leading weighted derivative from the
rotation, score and exceptional-event costs. All error constants are
uniform once the residual leading coefficient is bounded.
-/

public section

namespace SigmaModel.SpinContraction

/-- The integrated projection terms have the claimed output-size powers. -/
theorem derivative_error_arithmetic {M Mmax C R D₀ T g A N N₁ E F D D₁ : ℝ}
    (hM : 0 ≤ M) (hMmax : M ≤ Mmax) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hD₀ : 0 ≤ D₀) (hT : 0 ≤ T) (hg : 0 ≤ g) (hg₁ : g ≤ 1)
    (hA : 1 ≤ A) (hN : 0 ≤ N) (_hN₁ : 0 ≤ N₁)
    (hE : E ≤ g * N) (hF : F ≤ C * N * (2 * A) ^ 7)
    (hD : D ≤ M * N * (2 * A) ^ 6 + R * g * N * (2 * A) ^ 7 + E + 2 * g * F)
    (hD₁ : D₁ ≤ M * N₁ * (2 * A) ^ 10 +
      (1 + R + C * M + C * R + C ^ 2 * D₀) * N *
        (g * (2 * A) ^ 7 + (T + 1) * 2 ^ 6 * g * A ^ 7 +
          g * ((T + 1) * 2 ^ 7 * g * A ^ 8)) + E + 2 * g * F) :
    let K := 1 + R + C * Mmax + C * R + C ^ 2 * D₀
    let Cd := 1 + 128 * R + 256 * C + K * (128 + (T + 1) * 64 + (T + 1) * 128)
    D ≤ M * (2 * A) ^ 6 * N + Cd * g * N * A ^ 7 + g * N ∧
    D₁ ≤ M * (2 * A) ^ 10 * N₁ + Cd * g * N * A ^ 8 + g * N := by
  intro K Cd
  have hK : 0 ≤ K := by dsimp only [K]; positivity [hM.trans hMmax]
  have hCd : 0 ≤ Cd := by dsimp only [Cd]; positivity
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hp : A ^ 7 ≤ A ^ 8 := pow_le_pow_right₀ hA (by decide)
  have hEF : 2 * g * F ≤ 256 * C * g * N * A ^ 7 := by
    exact (mul_le_mul_of_nonneg_left hF (by positivity)).trans_eq (by ring)
  have hCd₀ : 128 * R + 256 * C ≤ Cd := by
    dsimp only [Cd]
    linarith only [mul_nonneg hK
      (show 0 ≤ 128 + (T + 1) * 64 + (T + 1) * 128 by positivity)]
  have hCd₁ : K * (128 + (T + 1) * 64 + (T + 1) * 128) + 256 * C ≤ Cd := by
    dsimp only [Cd]
    linarith only [hR]
  constructor
  · refine hD.trans ?_
    have H := mul_le_mul_of_nonneg_right hCd₀ (show 0 ≤ g * N * A ^ 7 by positivity)
    rw [mul_pow] at *
    dsimp only [Cd] at H
    nlinarith only [H, hEF, hE]
  · have hK' : 1 + R + C * M + C * R + C ^ 2 * D₀ ≤ K := by
      dsimp only [K]
      linarith only [mul_le_mul_of_nonneg_left hMmax hC]
    have hterm : g * (2 * A) ^ 7 + (T + 1) * 2 ^ 6 * g * A ^ 7 +
        g * ((T + 1) * 2 ^ 7 * g * A ^ 8) ≤
        (128 + (T + 1) * 64 + (T + 1) * 128) * g * A ^ 8 := by
      have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 128 * g by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hp (show 0 ≤ (T + 1) * 64 * g by positivity)
      have h₃ := mul_le_mul_of_nonneg_left hg₁
        (show 0 ≤ (T + 1) * 128 * g * A ^ 8 by positivity)
      rw [mul_pow]
      nlinarith only [h₁, h₂, h₃]
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hK' hN) hterm
      (show 0 ≤ g * (2 * A) ^ 7 + (T + 1) * 2 ^ 6 * g * A ^ 7 +
        g * ((T + 1) * 2 ^ 7 * g * A ^ 8) by positivity) (mul_nonneg hK hN)
    have heF := hEF.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    have H := mul_le_mul_of_nonneg_right hCd₁ (show 0 ≤ g * N * A ^ 8 by positivity)
    exact hD₁.trans (by nlinarith only [hprod, heF, hE, H])

end SigmaModel.SpinContraction
