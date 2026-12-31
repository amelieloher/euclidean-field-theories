module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Conditional exponential moments in the norms used for the old
difference (paper lines 1586 and 1626). -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A bound for both signed exponential moments controls the (L^p)
norms of the exponential of the absolute field and of the field itself. -/
theorem shift_exp_lp {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    {p a C : ℝ} (hp : 0 < p)
    (hplus : Integrable (fun z => Real.exp (p * (f z - a))) μ)
    (hminus : Integrable (fun z => Real.exp (-(p * (f z - a)))) μ)
    (hplus_le : (∫ z, Real.exp (p * (f z - a)) ∂μ) ≤ Real.exp C)
    (hminus_le : (∫ z, Real.exp (-(p * (f z - a))) ∂μ) ≤ Real.exp C) :
    MemLp (fun z => Real.exp |f z|) (ENNReal.ofReal p) μ ∧ MemLp f (ENNReal.ofReal p) μ ∧
      lpNorm (fun z => Real.exp |f z|) (ENNReal.ofReal p) μ ≤
        (2 * Real.exp C) ^ p⁻¹ * Real.exp |a| ∧
      lpNorm f (ENNReal.ofReal p) μ ≤ (2 * Real.exp C) ^ p⁻¹ * Real.exp |a| := by
  let G := fun z => Real.exp (p * |a|) *
    (Real.exp (p * (f z - a)) + Real.exp (-(p * (f z - a))))
  have hG : Integrable G μ := (hplus.add hminus).const_mul _
  have hab (z) : |f z| ≤ |a| + |f z - a| := by simpa using abs_add_le a (f z - a)
  have he (z) : Real.exp (p * |f z|) ≤ G z := by
    calc
      _ ≤ Real.exp (p * (|a| + |f z - a|)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hab z) hp.le)
      _ = Real.exp (p * |a|) * Real.exp |p * (f z - a)| := by
        rw [abs_mul, abs_of_pos hp, ← Real.exp_add, mul_add]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        rcases le_total 0 (p * (f z - a)) with h | h
        · rw [abs_of_nonneg h]
          exact le_add_of_nonneg_right (Real.exp_nonneg _)
        · rw [abs_of_nonpos h]
          exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have habs : AEStronglyMeasurable (fun z => |f z|) μ := continuous_abs.comp_aestronglyMeasurable hf
  have hmeas : AEStronglyMeasurable (fun z => Real.exp |f z|) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable habs
  have hpow : Integrable (fun z => Real.exp (p * |f z|)) μ := by
    have hh : AEStronglyMeasurable (fun z => Real.exp (p * |f z|)) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable (habs.const_mul p)
    exact hG.mono' hh (Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using he z)
  have hrpow (z) : ‖Real.exp |f z|‖ ^ p = Real.exp (p * |f z|) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), mul_comm p, Real.exp_mul]
  have hnorm := eLpNorm_norm_rpow (p := 1) (fun z => Real.exp |f z|) hmeas hp
  simp only [one_mul, hrpow] at hnorm
  have hmem : MemLp (fun z => Real.exp |f z|) (ENNReal.ofReal p) μ := by
    rw [memLp_iff]
    apply (ENNReal.rpow_lt_top_iff_of_pos hp).mp
    rw [← hnorm]
    exact (memLp_one_iff_integrable.mpr hpow).eLpNorm_lt_top
  have hle (z) : ‖f z‖ ≤ Real.exp |f z| := by
    rw [Real.norm_eq_abs]
    linarith only [Real.add_one_le_exp |f z|]
  have hfmem := hmem.mono' hf (Filter.Eventually.of_forall hle)
  have htop : (∫ z, G z ∂μ) ≤ Real.exp (p * |a|) * (2 * Real.exp C) := by
    unfold G
    rw [integral_const_mul, integral_add hplus hminus, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hplus_le hminus_le) (Real.exp_nonneg _)
  have hLp : lpNorm (fun z => Real.exp |f z|) (ENNReal.ofReal p) μ ≤
      (2 * Real.exp C) ^ p⁻¹ * Real.exp |a| := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp.not_ge]) ENNReal.ofReal_ne_top hmeas,
      ENNReal.toReal_ofReal hp.le]
    simp only [hrpow]
    calc
      _ ≤ (Real.exp (p * |a|) * (2 * Real.exp C)) ^ p⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg (fun _ => Real.exp_nonneg _))
          ((integral_mono hpow hG he).trans htop) (inv_nonneg.mpr hp.le)
      _ = _ := by
        rw [Real.mul_rpow (Real.exp_nonneg _) (by positivity), ← Real.exp_mul]
        have heq : p * |a| * p⁻¹ = |a| := by field_simp
        rw [heq, mul_comm]
  exact ⟨hmem, hfmem, hLp, (lpNorm_mono_real hmem hle).trans hLp⟩

end Phi44.Proofs
