module

public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Removing the squared mass from the doubling estimate

Cauchy–Schwarz at order `2m` in Step 3 of the proof of Lemma 8.5, using lower integrals.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ.Removal

/-- On the law of the freshly revealed noise, trade the squared mass in the
doubling estimate for its inverse second moment. -/
public theorem ratio_unweight_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Q J : Ω → ℝ≥0∞} (hQ : Measurable Q) (hJ : Measurable J)
    (hQpos : ∀ᵐ ω ∂P, Q ω ≠ 0 ∧ Q ω ≠ ⊤)
    (m : ℝ) {a b : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (L : ℝ≥0∞)
    (hinv : (∫⁻ ω, Q ω ^ (-2 : ℝ) ∂P) ≤ a * L ^ c)
    (hmoment : (∫⁻ ω, Q ω ^ 2 * J ω ^ (2 * m) ∂P) ≤ b * L) :
    (∫⁻ ω, J ω ^ m ∂P) ≤ (a * b) ^ (1 / 2 : ℝ) * L ^ ((c + 1) / 2) := by
  let f : Ω → ℝ≥0∞ := fun ω => (Q ω)⁻¹
  let g : Ω → ℝ≥0∞ := fun ω => Q ω * J ω ^ m
  have hf : Measurable f := hQ.inv
  have hg : Measurable g := hQ.mul (hJ.pow_const m)
  have hcauchy := ENNReal.lintegral_mul_le_Lp_mul_Lq P
    (by constructor <;> norm_num : Real.HolderConjugate 2 2) hf.aemeasurable hg.aemeasurable
  have hleft : (∫⁻ ω, (f * g) ω ∂P) = ∫⁻ ω, J ω ^ m ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hQpos] with ω hω
    change (Q ω)⁻¹ * (Q ω * J ω ^ m) = _
    rw [← mul_assoc, ENNReal.inv_mul_cancel hω.1 hω.2, one_mul]
  have hfi (ω : Ω) : f ω ^ (2 : ℝ) = Q ω ^ (-2 : ℝ) := by
    dsimp only [f]
    rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul]
    norm_num
  have hgi (ω : Ω) : g ω ^ (2 : ℝ) = Q ω ^ 2 * J ω ^ (2 * m) := by
    dsimp only [g]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ENNReal.rpow_ofNat, mul_comm m]
  rw [hleft] at hcauchy
  simp_rw [hfi, hgi] at hcauchy
  refine hcauchy.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hinv (by norm_num))
    (ENNReal.rpow_le_rpow hmoment (by norm_num))).trans_eq ?_)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    mul_mul_mul_comm]
  have hadd : L ^ c * L = L ^ (c + 1) := by
    rw [ENNReal.rpow_add_of_nonneg c 1 hc zero_le_one, ENNReal.rpow_one]
  rw [hadd, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  congr 2
  ring

end KPZ.Removal
