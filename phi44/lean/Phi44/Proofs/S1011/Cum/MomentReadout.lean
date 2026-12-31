module

public import Phi44.Proofs.S1011.Cum.WickCumulant
import Mathlib.Analysis.Complex.Exponential

/-!
# From site moments to fourth cumulants

The bounded early levels at paper line 3690 and the final subtraction at
lines 3750–3754.
-/

public section

open MeasureTheory

namespace Phi44.Proofs.Cum

theorem site_power_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : Measurable U) (n : ℕ)
    (hExp : Integrable (fun ω => Real.exp |U ω|) μ) {B : ℝ}
    (hB : (∫ ω, Real.exp |U ω| ∂μ) ≤ B) :
    Integrable (fun ω => U ω ^ n) μ ∧ |∫ ω, U ω ^ n ∂μ| ≤ (n.factorial : ℝ) * B := by
  have hpt (ω : Ω) : |U ω ^ n| ≤ (n.factorial : ℝ) * Real.exp |U ω| := by
    rw [abs_pow, mul_comm (n.factorial : ℝ)]
    exact (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)).mp
      (Real.pow_div_factorial_le_exp _ (abs_nonneg (U ω)) n)
  have hi := (hExp.const_mul (n.factorial : ℝ)).mono'
    (hU.pow_const n).aestronglyMeasurable (ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs] using hpt ω)
  refine ⟨hi, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ ω, ‖U ω ^ n‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (n.factorial : ℝ) * Real.exp |U ω| ∂μ :=
      integral_mono hi.norm (hExp.const_mul _) (fun ω => by
        simpa only [Real.norm_eq_abs] using hpt ω)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)

theorem cumulant_bound_from_exponential {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : Measurable U)
    (hExp : Integrable (fun ω => Real.exp |U ω|) μ) {B : ℝ}
    (hB : (∫ ω, Real.exp |U ω| ∂μ) ≤ B) :
    Integrable (fun ω => U ω ^ 4) μ ∧ Integrable (fun ω => U ω ^ 2) μ ∧
      |cum4 μ U| ≤ 24 * B + 12 * B ^ 2 := by
  obtain ⟨h4, hb4⟩ := site_power_moment hU 4 hExp hB
  obtain ⟨h2, hb2⟩ := site_power_moment hU 2 hExp hB
  norm_num [Nat.factorial] at hb4 hb2
  refine ⟨h4, h2, (abs_sub _ _).trans ?_⟩
  have hs : (∫ ω, U ω ^ 2 ∂μ) ^ 2 ≤ (2 * B) ^ 2 := by
    rw [← sq_abs (∫ ω, U ω ^ 2 ∂μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hb2 2
  rw [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg _))]
  nlinarith only [hb4, hs]

theorem cumulant_comparison_from_wick {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (η : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (U : Ω → ℝ) (V : Ξ → ℝ) {v g r K A L : ℝ}
    (hU4 : Integrable (fun ω => U ω ^ 4) μ) (hU2 : Integrable (fun ω => U ω ^ 2) μ)
    (hV4 : Integrable (fun ω => V ω ^ 4) η) (hV2 : Integrable (fun ω => V ω ^ 2) η)
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hK : 0 ≤ K)
    (hwick : |(∫ ω, U ω ^ 2 ∂μ) - v| ≤ K * g)
    (hrough : |(∫ ω, U ω ^ 2 ∂μ) - ∫ ω, V ω ^ 2 ∂η| ≤ K * (g ^ 2 + r))
    (hcompare : |(∫ ω, U ω ^ 4 - 6 * v * U ω ^ 2 + 3 * v ^ 2 ∂μ) -
      (∫ ω, V ω ^ 4 - 6 * v * V ω ^ 2 + 3 * v ^ 2 ∂η) + L| ≤ A * (g ^ 3 + r)) :
    |cum4 μ U - cum4 η V + L| ≤ (A + 15 * K ^ 2) * (g ^ 3 + r) := by
  rw [cum4_sub_eq_wick_sub μ η U V v hU4 hU2 hV4 hV2, sub_add_eq_add_sub]
  exact (abs_sub _ _).trans ((add_le_add hcompare
    (wick_second_moment_correction hg hg₁ hr hr₁ hK hwick hrough)).trans_eq (by ring))

end Phi44.Proofs.Cum
