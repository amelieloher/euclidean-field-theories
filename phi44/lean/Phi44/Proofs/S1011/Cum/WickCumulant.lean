module

public import Phi44.Defs.S1011.Chains
import Mathlib.Tactic.Ring

/-!
# Fourth cumulants and diagonal Wick moments

The identity at paper line 3585 and the subtraction at line 3752.
-/

public section

open MeasureTheory

namespace Phi44.Proofs.Cum

theorem wickProduct_four_diagonal {X : Type*} (C : X → X → ℝ) (x : X) (φ : X → ℝ) :
    wickProduct C 4 (fun _ => x) φ = φ x ^ 4 - 6 * C x x * φ x ^ 2 + 3 * C x x ^ 2 := by
  simp [wickProduct, Fin.tail, Fin.removeNth]
  ring

theorem cum4_eq_wick_sub_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (v : ℝ)
    (hfour : Integrable (fun ω => U ω ^ 4) μ) (htwo : Integrable (fun ω => U ω ^ 2) μ) :
    cum4 μ U = (∫ ω, U ω ^ 4 - 6 * v * U ω ^ 2 + 3 * v ^ 2 ∂μ) -
      3 * ((∫ ω, U ω ^ 2 ∂μ) - v) ^ 2 := by
  have hsub : Integrable (fun ω => U ω ^ 4 - 6 * v * U ω ^ 2) μ :=
    hfour.sub (htwo.const_mul (6 * v))
  rw [cum4, integral_add hsub (integrable_const (3 * v ^ 2)),
    integral_sub hfour (htwo.const_mul (6 * v)), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  ring

theorem cum4_sub_eq_wick_sub {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (η : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (U : Ω → ℝ) (V : Ξ → ℝ) (v : ℝ)
    (hUfour : Integrable (fun ω => U ω ^ 4) μ) (hUtwo : Integrable (fun ω => U ω ^ 2) μ)
    (hVfour : Integrable (fun ω => V ω ^ 4) η) (hVtwo : Integrable (fun ω => V ω ^ 2) η) :
    cum4 μ U - cum4 η V =
      (∫ ω, U ω ^ 4 - 6 * v * U ω ^ 2 + 3 * v ^ 2 ∂μ) -
      (∫ ω, V ω ^ 4 - 6 * v * V ω ^ 2 + 3 * v ^ 2 ∂η) -
      3 * ((∫ ω, U ω ^ 2 ∂μ) - (∫ ω, V ω ^ 2 ∂η)) *
        ((∫ ω, U ω ^ 2 ∂μ) + (∫ ω, V ω ^ 2 ∂η) - 2 * v) := by
  rw [cum4_eq_wick_sub_sq μ U v hUfour hUtwo, cum4_eq_wick_sub_sq η V v hVfour hVtwo]
  ring

/-- With the second Wick moment and the rough comparison bound in line 3754,
the change in the squared second-moment correction has cubic size. -/
theorem wick_second_moment_correction
    {u w v g r K : ℝ} (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hK : 0 ≤ K) (hwick : |u - v| ≤ K * g) (hrough : |u - w| ≤ K * (g ^ 2 + r)) :
    |3 * (u - w) * (u + w - 2 * v)| ≤ 15 * K ^ 2 * (g ^ 3 + r) := by
  have hre : u + w - 2 * v = 2 * (u - v) - (u - w) := by ring
  have hsum : |u + w - 2 * v| ≤ K * (2 * g + (g ^ 2 + r)) := by
    calc
      _ ≤ 2 * |u - v| + |u - w| := by
        rw [hre]
        simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using
          abs_sub (2 * (u - v)) (u - w)
      _ ≤ 2 * (K * g) + K * (g ^ 2 + r) := by gcongr
      _ = _ := by ring
  have hg₂ : g ^ 2 ≤ g := by nlinarith only [mul_nonneg hg (sub_nonneg.mpr hg₁)]
  have hg₄ : g ^ 4 ≤ g ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hg₁ (show 0 ≤ g ^ 3 by positivity)]
  have hgr : g * r ≤ r := by nlinarith only [mul_le_mul_of_nonneg_right hg₁ hr]
  have hg₂r : g ^ 2 * r ≤ r := by
    nlinarith only [mul_le_mul_of_nonneg_right (hg₂.trans hg₁) hr]
  have hr₂ : r ^ 2 ≤ r := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr₁)]
  have hpoly : (g ^ 2 + r) * (2 * g + (g ^ 2 + r)) ≤ 4 * (g ^ 3 + r) + r := by
    nlinarith only [hg₄, hgr, hg₂r, hr₂, show 0 ≤ g ^ 3 by positivity]
  rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)]
  calc
    _ ≤ 3 * (K * (g ^ 2 + r)) * (K * (2 * g + (g ^ 2 + r))) := by gcongr
    _ = 3 * K ^ 2 * ((g ^ 2 + r) * (2 * g + (g ^ 2 + r))) := by ring
    _ ≤ _ := by
      have hgood : (g ^ 2 + r) * (2 * g + (g ^ 2 + r)) ≤ 5 * (g ^ 3 + r) := by
        nlinarith only [hpoly, show 0 ≤ g ^ 3 by positivity]
      calc
        _ ≤ 3 * K ^ 2 * (5 * (g ^ 3 + r)) := by gcongr
        _ = _ := by ring


end Phi44.Proofs.Cum
