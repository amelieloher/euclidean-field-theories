module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8a.StepA.Stiffness

/-!
# Scalar coefficient arithmetic in the stiffness expansion

The mean value estimate with the reference denominator gives the two
stiffness estimates on paper lines 2064–2068.
-/

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {ν ν' t T gm a A K' CAe CJ' Bp Av CS CL BR : ℝ}

/-- Collect the scalar errors in the expansion about the old stiffness. -/
public theorem stepA_stiffness_errors (htEq : T = (b : ℝ)^2 * t)
    (hg : 0 ≤ gm) (ha : 0 ≤ a) (hag : a ≤ A * gm) (hA : 0 ≤ A) (hK' : 0 ≤ K')
    (hCAe : 0 ≤ CAe) (hCJ' : 0 ≤ CJ') (hBp : 0 ≤ Bp) (hAv : 0 ≤ Av)
    (hCS : 0 ≤ CS) (hCL : 0 ≤ CL) (hBR : 0 ≤ BR)
    (H' : TorusField N → ℝ) (D : ℝ → ℝ) (Ea J : Matrix (TorusSite N) (TorusSite N) ℝ) :
    let S := stepS b m N ν t
    let ψ := coordPsi b (m + 1) N T H'
    let d := -secondMoment (refInvDerivNu b (m + 1) N ν T)
    let p := 6 * ν^4 * gm^2 * shapeDefect b (m + 1) N ν T S
    let E₀ := CAe * (K' * gm^3 + a * gm)
    let CA := CAe + 2 * (CS + Bp * Av * CAe * (1 + A)) + 1
    let C₂ := 2 * (Bp * Av * CAe * (K' + 1) + CJ' * K') +
      4 * CS * (CL + 2 * BR * (b : ℝ)^4) + 1
    ν ∈ Set.Icc (1 / 2 : ℝ) 2 → ν' ∈ Set.Icc (1 / 2 : ℝ) 2 →
    1 / 2 ≤ d → ψ ν' = 0 →
    (∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, HasDerivWithinAt ψ (D u) (Set.Icc (1 / 2) 2) u ∧
      1 / 2 ≤ D u ∧ |D u - d| ≤ CL * gm + (2 * BR * (b : ℝ)^4) * t^2) →
    ψ ν = -p + shapeDefect b (m + 1) N ν T Ea + secondMoment J →
    |p| ≤ CS * gm^2 → |shapeDefect b (m + 1) N ν T Ea| ≤ Bp * (Av * E₀) →
    |secondMoment J| ≤ CJ' * t^2 * (K' * gm^2) →
    |ν' - ν| ≤ CA * (gm^2 + K' * gm^3) + 2 * CJ' * K' * t^2 * gm^2 ∧
    |ν' - (ν + betaPrimeCoef b m N ν t * gm^2)| ≤ C₂ * (gm^3 + t^2 * gm^2 + a * gm) := by
  intro S ψ d p E₀ CA C₂ hν hν' hD₀ hroot hDnear hΨeq hp hPEa hJ₂
  obtain ⟨hs, he⟩ := stepA_stiffnessEstimate hν hν' hDnear hD₀ hroot hΨeq hPEa hJ₂
  have hβ : p / d = betaPrimeCoef b m N ν t * gm^2 := by
    dsimp only [p, S, d, betaPrimeCoef]
    rw [htEq]
    ring
  rw [hβ] at he
  have hfirst : |ν' - ν| ≤ CA * (gm^2 + K' * gm^3) + 2 * CJ' * K' * t^2 * gm^2 := by
    refine hs.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp le_rfl) le_rfl) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
    have hA' := mul_le_mul_of_nonneg_right hag hg
    have hh := mul_le_mul_of_nonneg_left hA' (show 0 ≤ Bp * Av * CAe by positivity)
    have hh' : 0 ≤ K' * gm^3 := by positivity
    have hk : 0 ≤ CAe * (gm^2 + K' * gm^3) := by positivity
    have hrest := mul_nonneg (show 0 ≤ 2 * CS + 2 * Bp * Av * CAe * A + 1 by positivity) hh'
    have hrest' := mul_nonneg (show 0 ≤ 2 * Bp * Av * CAe + 1 by positivity) (sq_nonneg gm)
    dsimp only [CA, E₀]
    nlinarith only [hh, hk, hrest, hrest']
  have hsecond : |ν' - (ν + betaPrimeCoef b m N ν t * gm^2)| ≤ C₂ * (gm^3 + t^2 * gm^2 + a * gm) := by
    have hh := he.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 4))
      (show 0 ≤ CL * gm + (2 * BR * (b : ℝ)^4) * t^2 by positivity)) _)
    refine hh.trans ?_
    dsimp only [C₂, E₀]
    have h1 : gm^3 ≤ gm^3 + t^2 * gm^2 + a * gm := by
      linarith only [show 0 ≤ t^2 * gm^2 by positivity, mul_nonneg ha hg]
    have h2 : t^2 * gm^2 ≤ gm^3 + t^2 * gm^2 + a * gm := by linarith only [show 0 ≤ gm^3 by positivity, mul_nonneg ha hg]
    have h3 : a * gm ≤ gm^3 + t^2 * gm^2 + a * gm := by
      linarith only [show 0 ≤ gm^3 by positivity, show 0 ≤ t^2 * gm^2 by positivity]
    have hh₁ := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Bp * Av * CAe * K' + 4 * CS * CL by positivity)
    have hh₂ := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * CJ' * K' + 4 * CS * (2 * BR * (b : ℝ)^4) by positivity)
    have hh₃ := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * Bp * Av * CAe by positivity)
    nlinarith only [hh₁, hh₂, hh₃, show 0 ≤ gm^3 + t^2 * gm^2 + a * gm by positivity]
  exact ⟨hfirst, hsecond⟩

end Phi44.Proofs
