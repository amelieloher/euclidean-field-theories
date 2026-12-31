module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# HSEquation, helper: the thresholds in `β`

`K(log β) β⁻¹ ≤ 1` for large `β`, where `K(L) = ρ(1 + C_J) + C_Γ(2 + M_P)`, `ρ = 2L^a`,
`M_P = n C_Y (1 + ρ)^{n+2} + M_R` is the factor of the far links: `K(L) ≤ K_c L^{a(n+2)}` for `L ≥ 1`, and a power
of `log β` is `o(β)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HSEquation

open Filter

/-- The factor of the far links. -/
def kfar (a CJ CΓ CY MR : ℝ) (n : ℕ) (L : ℝ) : ℝ :=
  2 * L ^ a * (1 + CJ) + CΓ * (2 + (n * (CY * (1 + 2 * L ^ a) ^ (n + 2)) + MR))

theorem kfar_le {a CJ CΓ CY MR : ℝ} (ha : 0 ≤ a) (hCJ : 0 ≤ CJ) (hCΓ : 0 ≤ CΓ) (hCY : 0 ≤ CY) (hMR : 0 ≤ MR)
    (n : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    kfar a CJ CΓ CY MR n L ≤ (2 * (1 + CJ) + CΓ * (2 + n * CY * 3 ^ (n + 2) + MR)) * L ^ (a * (n + 2)) := by
  have hX : 1 ≤ L ^ a := Real.one_le_rpow hL ha
  have hXY : L ^ (a * (n + 2)) = (L ^ a) ^ (n + 2) := by
    rw [Real.rpow_mul (by linarith)]
    norm_cast
  have hY1 : 1 ≤ L ^ (a * (n + 2)) := by rw [hXY]; exact one_le_pow₀ hX
  have hXle : L ^ a ≤ L ^ (a * (n + 2)) := by
    rw [hXY]
    calc L ^ a = (L ^ a) ^ 1 := (pow_one _).symm
      _ ≤ (L ^ a) ^ (n + 2) := pow_le_pow_right₀ hX (by omega)
  have hpow : (1 + 2 * L ^ a) ^ (n + 2) ≤ 3 ^ (n + 2) * L ^ (a * (n + 2)) := by
    rw [hXY, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  unfold kfar
  have h1 : 2 * L ^ a * (1 + CJ) ≤ 2 * (1 + CJ) * L ^ (a * (n + 2)) := by nlinarith
  have h2 : (n : ℝ) * (CY * (1 + 2 * L ^ a) ^ (n + 2)) ≤ n * CY * 3 ^ (n + 2) * L ^ (a * (n + 2)) := by
    have : CY * (1 + 2 * L ^ a) ^ (n + 2) ≤ CY * (3 ^ (n + 2) * L ^ (a * (n + 2))) :=
      mul_le_mul_of_nonneg_left hpow hCY
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h3 : CΓ * (2 + (n * (CY * (1 + 2 * L ^ a) ^ (n + 2)) + MR)) ≤
      CΓ * ((2 + n * CY * 3 ^ (n + 2) + MR) * L ^ (a * (n + 2))) := by
    refine mul_le_mul_of_nonneg_left ?_ hCΓ
    have : 0 ≤ (n : ℝ) * CY * 3 ^ (n + 2) := by positivity
    nlinarith
  nlinarith

end YMFlow.M2.Proofs.HSEquation
