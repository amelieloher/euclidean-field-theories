module

public import Phi44Eps.Proofs.S1112.Shifted.Resolvent
public import Phi44Eps.Proofs.S1112.Shifted.Weights
import Phi44Eps.Proofs.S1112.Shifted.Series

/-!
# Weights integrated against a series of convolution powers

Paper `paper/phi44eps.tex`, lines 4375–4377: "in a term of (e.ampl.shifted) with `j ≥ 1` we apply the first bound in (e.ampl.conv) to one factor and the second one to another. The other factors have bounded total mass."
Here `P` is a finite measure on `ℝ³` with `∫|x-y|⁻² dP ≤ A|y|^{-s}`, `∫|x-y|^{-s} dP ≤ B` and `∫(1+|x|²) dP ≤ M`, and the coefficient `u` satisfies `2|u|M ≤ 1/2`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Shifted

theorem power_sub_comm (s : ℝ) (x y : Space) : power s (x - y) = power s (y - x) := by rw [power, power, enorm_sub_rev]

/-- The weight `1 + |x|²`. -/
@[expose] noncomputable def moment (x : Space) : ℝ≥0∞ := ENNReal.ofReal (1 + ‖x‖ ^ 2)

private theorem measurable_moment : Measurable moment := by unfold moment; fun_prop

private theorem moment_add_le (a b : Space) : moment (a + b) ≤ moment a * (2 * moment b) := by
  have e (z : ℝ) : 2 * ENNReal.ofReal z = ENNReal.ofReal (2 * z) := by rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  rw [moment, moment, moment, e, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖b‖)]

variable {P : Measure Space} [IsFiniteMeasure P] {A B M : ℝ≥0∞} {s u : ℝ}

omit [IsFiniteMeasure P] in
theorem univ_le_of_moment (hM : ∫⁻ x, moment x ∂P ≤ M) : P Set.univ ≤ M := by
  refine le_trans ?_ hM
  rw [← lintegral_one]
  refine lintegral_mono fun x => ?_
  rw [moment, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖x‖])

private theorem lintegral_convPow_succ (j : ℕ) {f : Space → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂convPow P (j + 1) = ∫⁻ a, ∫⁻ b, f (a + b) ∂P ∂convPow P j := by
  rw [convPow, Measure.lintegral_conv hf]

private theorem moment_convPow_le (hM : ∫⁻ x, moment x ∂P ≤ M) (j : ℕ) : ∫⁻ x, moment x ∂convPow P j ≤ (2 * M) ^ j := by
  induction j with
  | zero => simp [convPow, moment]
  | succ j ih =>
    rw [lintegral_convPow_succ j measurable_moment]
    calc ∫⁻ a, ∫⁻ b, moment (a + b) ∂P ∂convPow P j ≤ ∫⁻ a, moment a * (2 * M) ∂convPow P j := by
          refine lintegral_mono fun a => (lintegral_mono fun b => moment_add_le a b).trans ?_
          rw [lintegral_const_mul _ (measurable_moment.const_mul _), lintegral_const_mul _ measurable_moment]
          exact mul_le_mul_right (mul_le_mul_right hM _) _
      _ ≤ (2 * M) ^ (j + 1) := by
          rw [lintegral_mul_const _ measurable_moment, pow_succ]
          exact mul_le_mul_left ih _

private theorem shift_eq (s : ℝ) (a b y : Space) : power s (a + b - y) = power s (b - (y - a)) := by congr 1; abel

private theorem measurable_shift (s : ℝ) (y : Space) : Measurable fun x => power s (x - y) := (measurable_power s).comp (measurable_id.sub_const y)

private theorem second_convPow_le (hB : ∀ y, ∫⁻ x, power s (x - y) ∂P ≤ B) (j : ℕ) (y : Space) : ∫⁻ x, power s (x - y) ∂convPow P (j + 1) ≤ B * P Set.univ ^ j := by
  rw [lintegral_convPow_succ j (measurable_shift s y), ← convPow_univ P j, ← lintegral_const]
  refine lintegral_mono fun a => ?_
  simp only [shift_eq]
  exact hB (y - a)

private theorem first_convPow_le (hA : ∀ y, ∫⁻ x, power 2 (x - y) ∂P ≤ A * power s y) (hB : ∀ y, ∫⁻ x, power s (x - y) ∂P ≤ B) (j : ℕ) (y : Space) :
    ∫⁻ x, power 2 (x - y) ∂convPow P (j + 1 + 1) ≤ A * (B * P Set.univ ^ j) := by
  rw [lintegral_convPow_succ (j + 1) (measurable_shift 2 y)]
  refine le_trans (lintegral_mono fun a => ?_) (((lintegral_const_mul A (measurable_shift s y)).le).trans (mul_le_mul_right (second_convPow_le hB j y) _))
  simp only [shift_eq]
  rw [power_sub_comm s a y]
  exact hA (y - a)

private theorem tsum_half_le {f : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ j, f j ≤ c * 2⁻¹ ^ j) : ∑' j, f j ≤ c * 2 := by
  refine (ENNReal.tsum_le_tsum h).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

omit [IsFiniteMeasure P] in
private theorem lintegral_majorant (f : Space → ℝ≥0∞) : ∫⁻ x, f x ∂majorant u P = ∑' j : ℕ, ENNReal.ofReal |u| ^ j * ∫⁻ x, f x ∂convPow P (j + 1) := by
  rw [majorant, lintegral_sum_measure]
  refine tsum_congr fun j => ?_
  rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_pow (abs_nonneg u)]

section Majorant

variable (hM : ∫⁻ x, moment x ∂P ≤ M) (hu : ENNReal.ofReal |u| * (2 * M) ≤ 2⁻¹)

include hM hu

theorem moment_majorant_le : ∫⁻ x, moment x ∂majorant u P ≤ 2 * M * 2 := by
  rw [lintegral_majorant]
  refine tsum_half_le fun j => (mul_le_mul_right (moment_convPow_le hM (j + 1)) _).trans ?_
  rw [pow_succ, ← mul_assoc, ← mul_pow, mul_comm]
  exact mul_le_mul_right (pow_le_pow_left' hu j) _

omit [IsFiniteMeasure P] in
private theorem univ_pow_le (j : ℕ) : ENNReal.ofReal |u| ^ j * P Set.univ ^ j ≤ 2⁻¹ ^ j := by
  rw [← mul_pow]
  refine pow_le_pow_left' ((mul_le_mul_right ((univ_le_of_moment hM).trans ?_) _).trans hu) j
  exact le_mul_of_one_le_left zero_le one_le_two

theorem second_majorant_le (hB : ∀ y, ∫⁻ x, power s (x - y) ∂P ≤ B) (y : Space) : ∫⁻ x, power s (x - y) ∂majorant u P ≤ B * 2 := by
  rw [lintegral_majorant]
  refine tsum_half_le fun j => (mul_le_mul_right (second_convPow_le hB j y) _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (univ_pow_le hM hu j) _

theorem first_majorant_le (hu1 : |u| ≤ 1) (hA : ∀ y, ∫⁻ x, power 2 (x - y) ∂P ≤ A * power s y) (hB : ∀ y, ∫⁻ x, power s (x - y) ∂P ≤ B) (y : Space) :
    ∫⁻ x, power 2 (x - y) ∂majorant u P ≤ A * power s y + A * B * 2 := by
  rw [lintegral_majorant, tsum_eq_zero_add' ENNReal.summable]
  refine add_le_add ?_ (tsum_half_le fun j => (mul_le_mul_right (first_convPow_le hA hB j y) _).trans ?_)
  · rw [pow_zero, one_mul, zero_add, convPow_one]
    exact hA y
  · have h1 : ENNReal.ofReal |u| ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hu1
    calc ENNReal.ofReal |u| ^ (j + 1) * (A * (B * P Set.univ ^ j)) = ENNReal.ofReal |u| * (A * B * (ENNReal.ofReal |u| ^ j * P Set.univ ^ j)) := by ring
      _ ≤ 1 * (A * B * 2⁻¹ ^ j) := mul_le_mul' h1 (mul_le_mul_right (univ_pow_le hM hu j) _)
      _ = _ := one_mul _

end Majorant

end Phi44Eps.Proofs.Shifted
