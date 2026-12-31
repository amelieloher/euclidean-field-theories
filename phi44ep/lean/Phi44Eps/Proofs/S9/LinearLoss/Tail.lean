module

public import Phi44Eps.Statements.S9.Forms
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exponentials on `ℝ³`

The functions `tail c z = e^{-c|z|}` with values in `[0,∞]`, and their integrals. They are the weights in Lemma 9.11(i) and in Step 1 of the proof of Theorem 9.10 (`paper/phi44eps.tex`, lines 3206 and 3248–3275).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearLoss

/-- `e^{-c|z|}` in `[0,∞]`. -/
@[expose] noncomputable def tail (c : ℝ) (z : Space) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(c * ‖z‖)))

theorem measurable_tail (c : ℝ) : Measurable (tail c) := (by fun_prop : Continuous fun z : Space => Real.exp (-(c * ‖z‖))).measurable.ennreal_ofReal

theorem tail_le_one {c : ℝ} (hc : 0 ≤ c) (z : Space) : tail c z ≤ 1 := by
  rw [tail, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

theorem tail_ne_top (c : ℝ) (z : Space) : tail c z ≠ ⊤ := ENNReal.ofReal_ne_top

theorem tail_near {c : ℝ} (hc : 0 ≤ c) {z z' : Space} (h : ‖z - z'‖ ≤ 1) : tail c z ≤ ENNReal.ofReal (Real.exp c) * tail c z' := by
  rw [tail, tail, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : ‖z'‖ ≤ ‖z‖ + 1 := by
    have := norm_sub_norm_le z' z
    rw [norm_sub_rev] at this
    linarith
  linarith [mul_le_mul_of_nonneg_left h1 hc]

private theorem integrable_exp_neg_norm : Integrable fun w : Space => Real.exp (-‖w‖) := by
  have h4 : Integrable fun p : Space => (1 + ‖p‖) ^ (-(4 : ℝ)) := integrable_one_add_norm (by simp; norm_num)
  refine (h4.const_mul (24 * Real.exp 1)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_)
  have h1 : 0 < 1 + ‖p‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h2 := Real.pow_div_factorial_le_exp (1 + ‖p‖) h1.le 4
  rw [div_le_iff₀ (by positivity)] at h2
  have h5 : (1 + ‖p‖) ^ (4 : ℝ) = (1 + ‖p‖) ^ 4 := by exact_mod_cast Real.rpow_natCast (1 + ‖p‖) 4
  rw [h5]
  calc _ ≤ Real.exp (-‖p‖) * (Real.exp (1 + ‖p‖) * (Nat.factorial 4 : ℕ)) := by gcongr
    _ = (Real.exp (-‖p‖) * Real.exp (1 + ‖p‖)) * (Nat.factorial 4 : ℕ) := by ring
    _ = _ := by rw [← Real.exp_add, show -‖p‖ + (1 + ‖p‖) = 1 by ring]; norm_num [Nat.factorial]; ring

private theorem exp_smul {c : ℝ} (hc : 0 < c) : (fun w : Space => Real.exp (-(c * ‖w‖))) = fun w => Real.exp (-‖c • w‖) := by
  funext w
  rw [norm_smul, Real.norm_of_nonneg hc.le]

theorem integrable_tail {c : ℝ} (hc : 0 < c) : Integrable fun w : Space => Real.exp (-(c * ‖w‖)) := by
  rw [exp_smul hc]
  exact (integrable_comp_smul_iff volume (fun w : Space => Real.exp (-‖w‖)) hc.ne').2 integrable_exp_neg_norm

/-- `∫ e^{-|z|} dz`. -/
noncomputable def tailInt : ℝ := ∫ w : Space, Real.exp (-‖w‖)

theorem tailInt_pos : 0 < tailInt :=
  (integral_pos_iff_support_of_nonneg (fun w => (Real.exp_pos _).le) integrable_exp_neg_norm).2 (by
    rw [Function.support_eq_univ fun w => (Real.exp_pos _).ne']
    simp)

theorem lintegral_tail {c : ℝ} (hc : 0 < c) : ∫⁻ z, tail c z = ENNReal.ofReal ((c ^ 3)⁻¹ * tailInt) := by
  unfold tail
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_tail hc) (.of_forall fun z => (Real.exp_pos _).le), exp_smul hc, Measure.integral_comp_smul volume (fun w : Space => Real.exp (-‖w‖)) c]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  rw [abs_of_pos (by positivity)]
  rfl

variable {l : ℕ}

/-- `∫ ∏ e^{-c|y_i - p_i|} dp`. -/
theorem lintegral_prod_tail {c : ℝ} (hc : 0 < c) (y : Fin l → Space) : ∫⁻ p : Fin l → Space, ∏ i, tail c (y i - p i) = ENNReal.ofReal ((c ^ 3)⁻¹ * tailInt) ^ l := by
  have h0 (i : Fin l) : Integrable fun z : Space => Real.exp (-(c * ‖y i - z‖)) := (integrable_tail hc).comp_sub_left (y i)
  have h1 : ∫⁻ p : Fin l → Space, ∏ i, tail c (y i - p i) = ENNReal.ofReal (∫ p : Fin l → Space, ∏ i, Real.exp (-(c * ‖y i - p i‖))) := by
    have h3 : Integrable (fun p : Fin l → Space => ∏ i, Real.exp (-(c * ‖y i - p i‖))) volume := Integrable.fintype_prod (f := fun i z => Real.exp (-(c * ‖y i - z‖))) h0
    rw [ofReal_integral_eq_lintegral_ofReal h3 (.of_forall fun p => prod_nonneg fun i _ => (Real.exp_pos _).le)]
    refine lintegral_congr fun p => ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    rfl
  have h2 (i : Fin l) : ∫ z : Space, Real.exp (-(c * ‖y i - z‖)) = (c ^ 3)⁻¹ * tailInt := by
    rw [integral_sub_left_eq_self (fun z : Space => Real.exp (-(c * ‖z‖))) volume (y i)]
    have h3 := lintegral_tail hc
    unfold tail at h3
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_tail hc) (.of_forall fun z => (Real.exp_pos _).le)] at h3
    have := tailInt_pos
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun z => (Real.exp_pos _).le) (by positivity)).1 h3
  rw [h1, integral_fintype_prod_volume_eq_prod (fun i z => Real.exp (-(c * ‖y i - z‖))), prod_congr rfl fun i _ => h2 i, prod_const, card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by have := tailInt_pos; positivity)]

end Phi44Eps.Proofs.LinearLoss
