module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Phi44.Proofs.S1314.MobilityExp.Calculus

/-!
# One late band (paper lines 4909–4914)

From `g_j√(I₀ − ζ) − D g_n ≤ ‖W_r‖/r ≤ g_j√(I₀ + ζ) + D g_n` and `|g_j/g_n − 1| ≤ τ`, with `ζ, τ, D` small, the
derivative `∂_rα_r = 2‖W_r‖²/r³` lies within `2ηg_n²/r` of `2I₀g_n²/r`.
-/

namespace Phi44.Proofs.MobilityExpAux

/-- **One late band**, in real numbers. -/
public theorem late_band_real {W r gj gn I ζ τ Dk η : ℝ} (hW : 0 ≤ W) (hr : 0 < r) (hgn : 0 < gn)
    (hI : 0 < I) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hζI : ζ ≤ I)
    (hKζ : (Real.sqrt I + 2 / Real.sqrt I + 1) * ζ ≤ Real.sqrt I)
    (hη : 2 * Real.sqrt I * ((Real.sqrt I + 2 / Real.sqrt I + 1) * ζ) +
      ((Real.sqrt I + 2 / Real.sqrt I + 1) * ζ) ^ 2 ≤ η)
    (hτ : τ ≤ ζ) (hD : Dk ≤ ζ)
    (hj1 : (1 - τ) * gn ≤ gj) (hj2 : gj ≤ (1 + τ) * gn)
    (hlo : gj * Real.sqrt (I - ζ) - Dk * gn ≤ Real.sqrt W / r)
    (hhi : Real.sqrt W / r ≤ gj * Real.sqrt (I + ζ) + Dk * gn) :
    2 * (I - η) * gn ^ 2 / r ≤ 2 * W / r ^ 3 ∧ 2 * W / r ^ 3 ≤ 2 * (I + η) * gn ^ 2 / r := by
  set s := Real.sqrt I with hs
  set κ := (s + 2 / s + 1) * ζ with hκ
  have hs0 : 0 < s := Real.sqrt_pos.2 hI
  have hss : s ^ 2 = I := Real.sq_sqrt hI.le
  have hκ0 : 0 ≤ κ := by positivity
  set x := Real.sqrt W / r with hx
  have hx0 : 0 ≤ x := by positivity
  have hup := sqrt_upper (I := I) (ε := ζ) (τ := τ) (D := Dk) hI hζ0 le_rfl hτ hD hζ1
  have hlow := sqrt_lower (I := I) (ε := ζ) (τ := τ) (D := Dk) hI hζ0 le_rfl hτ hD hζ1 hζI
  have hxU : x ≤ gn * (s + κ) := by
    have h1 : gj * Real.sqrt (I + ζ) ≤ (1 + τ) * gn * Real.sqrt (I + ζ) :=
      mul_le_mul_of_nonneg_right hj2 (Real.sqrt_nonneg _)
    have h2 : (1 + τ) * gn * Real.sqrt (I + ζ) + Dk * gn = gn * ((1 + τ) * Real.sqrt (I + ζ) + Dk) := by ring
    have h3 : gn * ((1 + τ) * Real.sqrt (I + ζ) + Dk) ≤ gn * (s + κ) := mul_le_mul_of_nonneg_left hup hgn.le
    linarith
  have hxL : gn * (s - κ) ≤ x := by
    have h1 : (1 - τ) * gn * Real.sqrt (I - ζ) ≤ gj * Real.sqrt (I - ζ) :=
      mul_le_mul_of_nonneg_right hj1 (Real.sqrt_nonneg _)
    have h2 : (1 - τ) * gn * Real.sqrt (I - ζ) - Dk * gn = gn * ((1 - τ) * Real.sqrt (I - ζ) - Dk) := by ring
    have h3 : gn * (s - κ) ≤ gn * ((1 - τ) * Real.sqrt (I - ζ) - Dk) := mul_le_mul_of_nonneg_left hlow hgn.le
    linarith
  have hsκ : 0 ≤ s - κ := by linarith
  have hx2 : x ^ 2 = W / r ^ 2 := by rw [hx, div_pow, Real.sq_sqrt hW]
  have hsq1 : (gn * (s - κ)) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hxL 2
  have hsq2 : x ^ 2 ≤ (gn * (s + κ)) ^ 2 := pow_le_pow_left₀ hx0 hxU 2
  have hA : (s + κ) ^ 2 ≤ I + η := by
    have e : (s + κ) ^ 2 = s ^ 2 + (2 * s * κ + κ ^ 2) := by ring
    rw [e, hss]; linarith
  have hB : I - η ≤ (s - κ) ^ 2 := by
    have e : (s - κ) ^ 2 = s ^ 2 - (2 * s * κ + κ ^ 2) + 2 * κ ^ 2 := by ring
    have : 0 ≤ 2 * κ ^ 2 := by positivity
    rw [e, hss]; linarith
  have hW' : 2 * W / r ^ 3 = 2 * x ^ 2 / r := by
    rw [hx2]; field_simp
  rw [hW']
  constructor
  · apply div_le_div_of_nonneg_right _ hr.le
    have : (I - η) * gn ^ 2 ≤ (s - κ) ^ 2 * gn ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
    have e : (gn * (s - κ)) ^ 2 = (s - κ) ^ 2 * gn ^ 2 := by ring
    linarith
  · apply div_le_div_of_nonneg_right _ hr.le
    have : (s + κ) ^ 2 * gn ^ 2 ≤ (I + η) * gn ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
    have e : (gn * (s + κ)) ^ 2 = (s + κ) ^ 2 * gn ^ 2 := by ring
    linarith

end Phi44.Proofs.MobilityExpAux
