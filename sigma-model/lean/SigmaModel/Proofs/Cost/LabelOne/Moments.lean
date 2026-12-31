module

public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import SigmaModel.Statements.FormCalc.Subdivision

/-! The Hölder estimate used in L4820–L4824 and L4890–L4892. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostLabelOne

/-- The coefficient exponent for two coefficient factors, a weight and a cost. -/
noncomputable def coefficientOrder (p m : ℝ) : ℝ := 2 / (m⁻¹ - p⁻¹)

theorem coefficientOrder_ge {p m : ℝ} (hm : 1 < m) (hmp : m < p) :
    2 ≤ coefficientOrder p m := by
  have hm0 : 0 < m := by linarith
  have hp0 := hm0.trans hmp
  have hd := sub_pos.mpr (inv_strictAnti₀ hm0 hmp)
  have hm1 : m⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hm0]
    exact hm.le
  unfold coefficientOrder
  apply (le_div_iff₀ hd).mpr
  nlinarith [inv_pos.mpr hp0]

/-- Hölder for the paper's weighted square of a coefficient. -/
theorem weighted_square {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p m : ℝ} (hm : 1 < m) (hmp : m < p)
    {v a Z : Ω → ℝ}
    (hv : MemLp v (ENNReal.ofReal (m / (m - 1))) μ)
    (hv1 : lpNorm v (ENNReal.ofReal (m / (m - 1))) μ ≤ 1)
    (ha : MemLp a (ENNReal.ofReal (coefficientOrder p m)) μ)
    (hZ : MemLp Z (ENNReal.ofReal p) μ) :
    Integrable (fun x => v x * (a x) ^ 2 * Z x) μ ∧
    (∫ x, v x * (a x) ^ 2 * Z x ∂μ) ≤
      (lpNorm a (ENNReal.ofReal (coefficientOrder p m)) μ) ^ 2 *
        lpNorm Z (ENNReal.ofReal p) μ := by
  have hm0 : 0 < m := by linarith
  have hp0 := hm0.trans hmp
  have hd : 0 < m⁻¹ - p⁻¹ := sub_pos.mpr (inv_strictAnti₀ hm0 hmp)
  let q := coefficientOrder p m
  have hq0 : 0 < q := div_pos (by norm_num) hd
  have hqt : q⁻¹ + q⁻¹ = (q / 2)⁻¹ := by field_simp; norm_num
  obtain ⟨hA, hAb⟩ := Bg.LpTools.memLp_mul_and_lpNorm_le
    (half_pos hq0) hq0 hq0 hqt ha ha
  have hqp : (q / 2)⁻¹ + p⁻¹ = m⁻¹ := by
    dsimp [q, coefficientOrder]
    field_simp [hd.ne', hm0.ne', hp0.ne']; ring
  obtain ⟨hAZ, hAZb⟩ := Bg.LpTools.memLp_mul_and_lpNorm_le
    hm0 (half_pos hq0) hp0 hqp hA hZ
  have hw0 : 0 < m / (m - 1) := div_pos hm0 (by linarith)
  have hw : (m / (m - 1))⁻¹ + m⁻¹ = 1⁻¹ := by
    rw [inv_div]
    field_simp
    ring
  obtain ⟨hP, hPb⟩ := Bg.LpTools.memLp_mul_and_lpNorm_le
    zero_lt_one hw0 hm0 hw hv hAZ
  have hI : Integrable (fun x => v x * (a x * a x * Z x)) μ := by
    apply memLp_one_iff_integrable.mp
    simpa using hP
  have hlim : (∫ x, v x * (a x * a x * Z x) ∂μ) ≤
      lpNorm (fun x => v x * (a x * a x * Z x)) 1 μ := by
    rw [lpNorm_one_eq_integral_norm hI.aestronglyMeasurable]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x => v x * (a x * a x * Z x)))
  have hb : lpNorm (fun x => v x * (a x * a x * Z x)) 1 μ ≤
      lpNorm a (ENNReal.ofReal q) μ ^ 2 * lpNorm Z (ENNReal.ofReal p) μ := by
    have hAb' : lpNorm (fun x => a x * a x) (ENNReal.ofReal (q / 2)) μ ≤
        lpNorm a (ENNReal.ofReal q) μ ^ 2 := by simpa [pow_two] using hAb
    calc
      _ ≤ lpNorm v (ENNReal.ofReal (m / (m - 1))) μ *
          lpNorm (fun x => a x * a x * Z x) (ENNReal.ofReal m) μ := by simpa using hPb
      _ ≤ lpNorm (fun x => a x * a x * Z x) (ENNReal.ofReal m) μ := by
        simpa using mul_le_mul_of_nonneg_right hv1 lpNorm_nonneg
      _ ≤ _ := hAZb.trans (mul_le_mul_of_nonneg_right hAb' lpNorm_nonneg)
  simpa only [pow_two, mul_assoc] using And.intro hI (hlim.trans hb)

end SigmaModel.CostLabelOne

