module

public import SigmaModel.Proofs.Loc.Chords.Moments
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The fixed unweighted parent chord moment, L5007–L5010. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostAngleChord

/-- The unit-weight scaled chord estimate gives the ambient vector norm bound. -/
theorem unscale_chord {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p b C c : ℝ}
    (hp : 0 < p) (hb : 0 < b) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (f : Ω → E) (hf : StronglyMeasurable f)
    (h : locMoment μ p (fun _ => 1) (fun ω => Real.sqrt b * ‖f ω‖) ≤
      ENNReal.ofReal (C * Real.sqrt p) * locMoment μ p (fun _ => 1) (fun _ => 1) +
      ENNReal.ofReal (C * Real.exp (-c * Real.log b ^ 8 / p)) *
        eLpNorm (fun _ : Ω => (1 : ℝ)) 2 μ ^ p⁻¹) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * (Real.sqrt p + 1) / Real.sqrt b) := by
  have hm : locMoment μ p (fun _ => 1) (fun _ => 1) = 1 := by simp [locMoment]
  have h1 : eLpNorm (fun _ : Ω => (1 : ℝ)) 2 μ = 1 := by
    rw [eLpNorm_const 1 (by norm_num) (IsProbabilityMeasure.ne_zero μ)]
    simp
  have hE : Real.exp (-c * Real.log b ^ 8 / p) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (by positivity)) hp.le)
  have hn : locMoment μ p (fun _ => 1) (fun ω => Real.sqrt b * ‖f ω‖) =
      ENNReal.ofReal (Real.sqrt b) * eLpNorm f (ENNReal.ofReal p) μ := by
    have hmeas : Measurable (fun ω => Real.sqrt b * ‖f ω‖) :=
      measurable_const.mul hf.norm.measurable
    rw [LocChordWindow.moment_eq_weightedNorm μ measurable_const hmeas hp]
    simp only [ENNReal.ofReal_one]
    change eLpNorm (Real.sqrt b • fun ω => ‖f ω‖) _ (μ.withDensity 1) = _
    rw [withDensity_one, eLpNorm_const_smul, ← ofReal_norm,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), eLpNorm_norm f hf.aestronglyMeasurable]
  simp only [hm, h1, ENNReal.one_rpow, mul_one, hn] at h
  have h' : ENNReal.ofReal (Real.sqrt b) * eLpNorm f (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C * (Real.sqrt p + 1)) := by
    refine h.trans ?_
    rw [mul_add, mul_one, ENNReal.ofReal_add (by positivity) hC]
    exact add_le_add_right (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC hE)) _
  have hg := Real.sqrt_pos.mpr hb
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hg).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hg.le, show Real.sqrt b * (C * (Real.sqrt p + 1) / Real.sqrt b)
      = C * (Real.sqrt p + 1) by field_simp]
  exact h'

end SigmaModel.CostAngleChord
