module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Moment and probability estimates for the point bound in Lemma 10.2. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Boxes

/-- A scaled exponential moment controls each positive absolute moment. -/
public theorem norm_of_exp {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {c A C p : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hC : 0 < C) (hp : 0 < p)
    (hexp : (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |f ω| / A)) ∂Q) ≤ ENNReal.ofReal C) :
    eLpNorm f (ENNReal.ofReal p) Q ≤ ENNReal.ofReal ((p / c * C ^ (1 / p)) * A) := by
  let B := p * A / c
  have hB : 0 < B := div_pos (mul_pos hp hA) hc
  have hpoint (ω : Ω) : |f ω| ^ p ≤ B ^ p * Real.exp (c * |f ω| / A) := by
    have hu : 0 ≤ |f ω| / B := div_nonneg (abs_nonneg _) hB.le
    have h := (Real.rpow_le_rpow hu ((by linarith only [Real.add_one_le_exp (|f ω| / B)] : |f ω| / B ≤ Real.exp (|f ω| / B))) hp.le)
    rw [Real.div_rpow (abs_nonneg _) hB.le, ← Real.exp_mul] at h
    have he : |f ω| / B * p = c * |f ω| / A := by
      dsimp [B]
      field_simp
    rw [he, div_le_iff₀ (Real.rpow_pos_of_pos hB _), mul_comm] at h
    exact h
  have hpow : (∫⁻ ω, ‖f ω‖ₑ ^ p ∂Q) ≤ ENNReal.ofReal (B ^ p * C) := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (B ^ p) * ENNReal.ofReal (Real.exp (c * |f ω| / A)) ∂Q := by
        apply lintegral_mono
        intro ω
        dsimp only
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _)]
        exact ENNReal.ofReal_le_ofReal (hpoint ω)
      _ ≤ _ := by
        rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _)]
        exact mul_le_mul_right hexp _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  refine (ENNReal.rpow_le_rpow hpow (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ B ^ p * C) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hB.le _) hC.le, ← Real.rpow_mul hB.le,
    mul_one_div_cancel hp.ne', Real.rpow_one]
  congr 1
  dsimp [B]
  ring

/-- An absolute shift costs its magnitude in the moment estimate. -/
public theorem norm_add_const {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {f : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (a : ℝ) :
    eLpNorm (fun ω => f ω + a) (ENNReal.ofReal p) Q ≤
      eLpNorm f (ENNReal.ofReal p) Q + ENNReal.ofReal |a| := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have h := eLpNorm_add_le (μ := Q) (f := f) (g := fun _ => a) hp1
  rw [eLpNorm_const a (ENNReal.ofReal_ne_zero_iff.mpr hp0) (IsProbabilityMeasure.ne_zero Q),
    measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs] at h
  exact h

/-- Markov's inequality for a nonnegative real variable controlled in L¹. -/
public theorem prob_ge_of_norm_one {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {f : Ω → ℝ} (hf : Measurable f) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (h : eLpNorm f 1 Q ≤ ENNReal.ofReal b) :
    Q.real {ω | a ≤ |f ω|} ≤ b / a := by
  have hh := mul_meas_ge_le_lintegral (μ := Q) (f := fun ω => ENNReal.ofReal |f ω|)
    (by fun_prop) (ENNReal.ofReal a)
  have he : {ω | ENNReal.ofReal a ≤ ENNReal.ofReal |f ω|} = {ω | a ≤ |f ω|} := by
    ext ω
    exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)
  rw [he] at hh
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable] at h
  simp_rw [Real.enorm_eq_ofReal_abs] at h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh.trans h)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] at hreal
  rw [ENNReal.toReal_ofReal hb] at hreal
  change a * Q.real {ω | a ≤ |f ω|} ≤ b at hreal
  exact (le_div_iff₀ ha).2 (by rwa [mul_comm])

end KPZ.Boxes
