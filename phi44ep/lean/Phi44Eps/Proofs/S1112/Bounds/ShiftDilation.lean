module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Phi44Eps.Proofs.S1112.Bounds.Dilation
import Phi44Eps.Proofs.S1112.Bounds.SingleJump

/-!
# Dilation and parity of the mass-shifted covariance

Paper lines 4320–4323 and 4496. The positive and negative series scale
term by term with the power `r^α`, as the mass shift scales with the
opposite power. Absolute summability is an explicit hypothesis.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.Bounds

public theorem massShift_scale (ε : ℝ) {r : ℝ} (_hr : 0 < r) : massShift ε r = r ^ (-alphaExp ε) * massShift ε 1 := by
  have hd : cutMass ε r = r ^ (-alphaExp ε) * cutMass ε 1 := by rw [cutMass, cutMass, Real.one_rpow]; ring
  rw [massShift, massShift, hd]
  ring

private theorem conv_map_dil (r : ℝ) (P Q : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (P.map (fun x => r • x)).conv (Q.map (fun x => r • x)) = (P.conv Q).map (fun x => r • x) := by
  have hm : Measurable (fun x : Space => r • x) := by fun_prop
  simp only [Measure.conv]
  rw [Measure.map_prod_map P Q hm hm, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map hm (by fun_prop)]
  congr 1
  funext x
  simp [smul_add]

private theorem finite_convPower (P : Measure Space) [IsFiniteMeasure P] (n : ℕ) : IsFiniteMeasure (convPow P n) := by
  induction n with
  | zero => rw [convPow]; infer_instance
  | succ n ih => rw [convPow, Measure.conv]; infer_instance

private theorem convPower_dil (r : ℝ) (c : ℝ≥0∞) (hc : c ≠ ∞) (P : Measure Space) [IsFiniteMeasure P] (n : ℕ) :
    convPow (c • P.map (fun x => r • x)) n = c ^ n • (convPow P n).map (fun x => r • x) := by
  induction n with
  | zero => rw [convPow, convPow, pow_zero, one_smul, Measure.map_dirac' (by fun_prop : Measurable (fun x : Space => r • x)), smul_zero]
  | succ n ih =>
    have := finite_convPower P n
    have hfin : IsFiniteMeasure (c • P.map (fun x => r • x)) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
    rw [convPow, ih, Measure.conv_smul_left, Measure.conv_comm, Measure.conv_smul_left,
      Measure.conv_comm (P.map (fun x => r • x)), conv_map_dil, smul_smul, ← pow_succ, convPow]

private theorem convPower_even (P : Measure Space) [IsFiniteMeasure P] (hP : IsEvenMeasure P) (n : ℕ) : IsEvenMeasure (convPow P n) := by
  induction n with
  | zero => unfold IsEvenMeasure; rw [convPow, Measure.map_dirac' (measurable_neg : Measurable (fun x : Space => -x)), neg_zero]
  | succ n ih => have := finite_convPower P n; exact convolution_even ih hP

private theorem shift_terms_finite (ε r : ℝ) [IsFiniteMeasure (Measure.sum fun j : ℕ => ENNReal.ofReal (|massShift ε r| ^ j) • convPow (fixedCutCov ε r) (j + 1))] :
    IsFiniteMeasure (Measure.sum fun j : ℕ => ENNReal.ofReal (massShift ε r ^ j) • convPow (fixedCutCov ε r) (j + 1)) ∧
    IsFiniteMeasure (Measure.sum fun j : ℕ => ENNReal.ofReal (-(massShift ε r ^ j)) • convPow (fixedCutCov ε r) (j + 1)) := by
  constructor <;> refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (Measure.sum fun j : ℕ => ENNReal.ofReal (|massShift ε r| ^ j) • convPow (fixedCutCov ε r) (j + 1)) univ)⟩ <;>
    rw [Measure.sum_apply _ MeasurableSet.univ, Measure.sum_apply _ MeasurableSet.univ] <;> refine ENNReal.tsum_le_tsum fun j => ?_ <;>
    simp only [Measure.smul_apply, smul_eq_mul] <;> apply mul_le_mul' _ le_rfl <;> apply ENNReal.ofReal_le_ofReal
  · rw [← abs_pow]; exact le_abs_self _
  · rw [← abs_pow]; exact neg_le_abs _

public theorem shiftedCov_even (ε r : ℝ) [IsFiniteMeasure (fixedCutCov ε r)]
    [IsFiniteMeasure (Measure.sum fun j : ℕ => ENNReal.ofReal (|massShift ε r| ^ j) • convPow (fixedCutCov ε r) (j + 1))]
    (hP : IsEvenMeasure (fixedCutCov ε r)) : (shiftedCov ε r).map (fun x => -x) = shiftedCov ε r := by
  have h (c : ℕ → ℝ≥0∞) : (Measure.sum fun j => c j • convPow (fixedCutCov ε r) (j + 1)).map (fun x => -x) = Measure.sum fun j => c j • convPow (fixedCutCov ε r) (j + 1) := by
    rw [Measure.map_sum measurable_neg.aemeasurable]
    congr 1
    funext j
    rw [Measure.map_smul _ measurable_neg.aemeasurable, show ((convPow (fixedCutCov ε r) (j + 1)).map (fun x => -x)) = _ from convPower_even _ hP _]
  obtain ⟨hp, hn⟩ := shift_terms_finite ε r
  let P := Measure.sum fun j : ℕ => ENNReal.ofReal (massShift ε r ^ j) • convPow (fixedCutCov ε r) (j + 1)
  let Q := Measure.sum fun j : ℕ => ENNReal.ofReal (-(massShift ε r ^ j)) • convPow (fixedCutCov ε r) (j + 1)
  change (signedDiff P Q).map (fun x => -x) = signedDiff P Q
  have hm : (signedDiff P Q).map (fun x => -x) = signedDiff (P.map (fun x => -x)) (Q.map (fun x => -x)) := by
    symm
    simpa only [one_smul, ENNReal.ofReal_one] using signedDiff_scale P Q (fun x : Space => -x) measurable_neg (c := 1) zero_le_one
  rw [hm, show P.map (fun x => -x) = P from h _, show Q.map (fun x => -x) = Q from h _]

public theorem shiftedCov_scale (ε : ℝ) {r : ℝ} (hr : 0 < r) (hχ : 0 ≤ fixedScaledChi ε) [IsFiniteMeasure (fixedCutCov ε 1)]
    [IsFiniteMeasure (Measure.sum fun j : ℕ => ENNReal.ofReal (|massShift ε 1| ^ j) • convPow (fixedCutCov ε 1) (j + 1))] :
    shiftedCov ε r = r ^ alphaExp ε • (shiftedCov ε 1).map (fun x => r • x) := by
  let c := r ^ alphaExp ε
  have hc : 0 < c := Real.rpow_pos_of_pos hr _
  have hcr : r ^ (-alphaExp ε) = c⁻¹ := Real.rpow_neg hr.le _
  have hm : Measurable (fun x : Space => r • x) := by fun_prop
  have hscale (σ : ℝ) (j : ℕ) : ENNReal.ofReal (σ * massShift ε r ^ j) • convPow (fixedCutCov ε r) (j + 1) =
      ENNReal.ofReal c • (ENNReal.ofReal (σ * massShift ε 1 ^ j) • convPow (fixedCutCov ε 1) (j + 1)).map (fun x => r • x) := by
    rw [fixedCutCov_scale ε hr hχ, convPower_dil _ _ ENNReal.ofReal_ne_top, massShift_scale ε hr, hcr, mul_pow, inv_pow,
      smul_smul, Measure.map_smul _ hm.aemeasurable, smul_smul, ← ENNReal.ofReal_pow hc.le, ← ENNReal.ofReal_mul' (pow_nonneg hc.le _), ← ENNReal.ofReal_mul hc.le]
    congr 2
    rw [pow_succ]
    have hcn : c ^ j ≠ 0 := pow_ne_zero _ hc.ne'
    field_simp
  have hseries (σ : ℝ) : Measure.sum (fun j : ℕ => ENNReal.ofReal (σ * massShift ε r ^ j) • convPow (fixedCutCov ε r) (j + 1)) =
      ENNReal.ofReal c • (Measure.sum (fun j : ℕ => ENNReal.ofReal (σ * massShift ε 1 ^ j) • convPow (fixedCutCov ε 1) (j + 1))).map (fun x => r • x) := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_sum hm.aemeasurable, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hA, Measure.sum_apply _ hA, ← ENNReal.tsum_mul_left]
    congr 1
    funext j
    rw [hscale, Measure.smul_apply, smul_eq_mul]
  obtain ⟨hp, hn⟩ := shift_terms_finite ε 1
  unfold shiftedCov
  have hp' := hseries 1
  have hn' := hseries (-1)
  simp only [one_mul] at hp'
  simp only [neg_mul, one_mul] at hn'
  rw [hp', hn', signedDiff_scale _ _ _ hm hc.le]

end Phi44Eps.Proofs.Bounds
