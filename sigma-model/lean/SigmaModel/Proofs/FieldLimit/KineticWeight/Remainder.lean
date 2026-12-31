module

public import SigmaModel.Proofs.FieldLimit.KineticWeight.Profiles
public import SigmaModel.Proofs.FieldLimit.KineticWeight.Taylor

/-! Weighted fourth-order Taylor remainder for the kinetic convolution, L8062–L8065. -/

public section

open MeasureTheory Set

namespace SigmaModel.FieldKineticWeight

/-- The even Taylor remainder corresponding to one displacement. -/
@[expose] noncomputable def remainder (f : E2 → ℝ) (a : E2) (x : E2) : ℝ :=
  (f (x + a) + f (x - a)) / 2 - f x - iteratedFDeriv ℝ 2 f x (fun _ => a) / 2

theorem continuous_remainder {f : E2 → ℝ} (hf : ContDiff ℝ 4 f) (a : E2) :
    Continuous (remainder f a) := by
  unfold remainder
  have hc := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ
    (fun _ => a)).continuous.comp (hf.continuous_iteratedFDeriv (by norm_num))
  exact (((hf.continuous.comp (by fun_prop)).add (hf.continuous.comp (by fun_prop))).div_const _
    |>.sub hf.continuous).sub (hc.div_const _)

private theorem decay_shift_small (x a : E2) (ha : ‖a‖ ≤ 1) :
    decay (x + a) ≤ 256 * decay x := by
  have hx : ‖x‖ ≤ ‖x + a‖ + ‖a‖ := by
    simpa using (norm_sub_le (x + a) a)
  have hh : (1 + ‖x‖) ≤ 2 * (1 + ‖x + a‖) := by linarith [norm_nonneg (x+a)]
  unfold decay
  rw [← div_eq_mul_inv, inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h := pow_le_pow_left₀ (show 0 ≤ 1 + ‖x‖ by positivity) hh 8
  convert h using 1 <;> ring

private theorem derivative_bound {f : E2 → ℝ} {A : ℝ}
    (hb : ∀ k ≤ 4, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ A * decay x)
    (x a : E2) : |iteratedFDeriv ℝ 2 f x (fun _ => a)| ≤ A * decay x * ‖a‖ ^ 2 := by
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 f x).le_opNorm _).trans ?_
  simpa using mul_le_mul_of_nonneg_right (hb 2 (by decide) x) (sq_nonneg ‖a‖)

/-- A global estimate with translated envelopes and only four powers of the displacement. -/
theorem remainder_pointwise {f : E2 → ℝ} (hf : ContDiff ℝ 4 f) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ k ≤ 4, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ A * decay x)
    (x a : E2) :
    |remainder f a x| ≤ 256 * A * ‖a‖ ^ 4 *
      (decay x + decay (x + a) + decay (x - a)) := by
  by_cases ha : ‖a‖ ≤ 1
  · have hM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖iteratedFDeriv ℝ 4 f (x + t • a)‖ ≤ 256 * A * decay x ∧
        ‖iteratedFDeriv ℝ 4 f (x + t • (-a))‖ ≤ 256 * A * decay x := by
      constructor
      · apply (hb 4 le_rfl _).trans
        rw [mul_comm 256 A, mul_assoc]
        gcongr
        apply decay_shift_small
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        calc
          _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ ≤ 1 := by simpa using ha
      · apply (hb 4 le_rfl _).trans
        rw [mul_comm 256 A, mul_assoc]
        gcongr
        apply decay_shift_small
        rw [norm_smul, Real.norm_of_nonneg ht.1, norm_neg]
        calc
          _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ ≤ 1 := by simpa using ha
    exact (centeredTaylor hf x a _ hM).trans (by
      rw [mul_assoc (256*A), mul_comm (decay x) (‖a‖^4), ← mul_assoc]
      gcongr
      linarith [decay_nonneg (x+a), decay_nonneg (x-a)])
  · have h₁ : 1 ≤ ‖a‖ ^ 4 := one_le_pow₀ (le_of_not_ge ha)
    have h₂ : ‖a‖ ^ 2 ≤ ‖a‖ ^ 4 := pow_le_pow_right₀ (le_of_not_ge ha) (by decide)
    have hv (y : E2) : |f y| ≤ A * decay y := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb 0 (by decide) y
    have hd := derivative_bound hb x a
    unfold remainder
    calc
      _ ≤ (|f (x+a)| + |f (x-a)|) / 2 + |f x| +
          |iteratedFDeriv ℝ 2 f x (fun _ => a)| / 2 := by
        have h := abs_sub ((f (x+a)+f (x-a))/2 - f x)
          (iteratedFDeriv ℝ 2 f x (fun _ => a)/2)
        rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
        have h' := abs_sub ((f (x+a)+f (x-a))/2) (f x)
        rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h'
        linarith [abs_add_le (f (x+a)) (f (x-a))]
      _ ≤ (A*decay (x+a) + A*decay (x-a))/2 + A*decay x +
          A*decay x*‖a‖^2/2 := by gcongr <;> apply hv
      _ ≤ 256 * A * ‖a‖ ^ 4 * (decay x + decay (x+a) + decay (x-a)) := by
        have H₀ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hA (decay_nonneg x))
        have H₁ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hA (decay_nonneg (x+a)))
        have H₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hA (decay_nonneg (x-a)))
        have H₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hA (decay_nonneg x))
        nlinarith only [H₀,H₁,H₂,H₃,
          mul_nonneg (mul_nonneg hA (pow_nonneg (norm_nonneg a) 4)) (decay_nonneg x),
          mul_nonneg (mul_nonneg hA (pow_nonneg (norm_nonneg a) 4)) (decay_nonneg (x+a)),
          mul_nonneg (mul_nonneg hA (pow_nonneg (norm_nonneg a) 4)) (decay_nonneg (x-a))]

private theorem weighted_translate_decay (a : E2) :
    Integrable (fun x : E2 => (1 + ‖x‖) * decay (x+a)) ∧
    (∫ x : E2, (1 + ‖x‖) * decay (x+a)) ≤
      (1 + ‖a‖) * ∫ x : E2, (1 + ‖x‖) * decay x := by
  let G : E2 → ℝ := fun x => (1 + ‖a‖) * ((1 + ‖x‖) * decay x)
  have hG : Integrable G := integrable_weighted_decay.const_mul _
  have hGi := hG.comp_add_right a
  have hc : Continuous (fun x : E2 => (1 + ‖x‖) * decay (x+a)) := by
    unfold decay
    exact (by fun_prop : Continuous (fun x : E2 => 1 + ‖x‖)).mul
      ((by fun_prop : Continuous (fun x : E2 => (1 + ‖x+a‖)^8)).inv₀ (fun x => by positivity))
  have hb (x : E2) : (1 + ‖x‖) * decay (x+a) ≤ G (x+a) := by
    have hx : ‖x‖ ≤ ‖x+a‖ + ‖a‖ := by simpa using norm_sub_le (x+a) a
    unfold G
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (decay_nonneg _)
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg (x+a))]
  have hi := hGi.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (decay_nonneg _))]
    exact hb x)
  refine ⟨hi, (integral_mono hi hGi hb).trans_eq ?_⟩
  rw [integral_add_right_eq_self]
  exact integral_const_mul _ _

/-- The weighted L¹ norm of a centered Taylor remainder grows with the fourth
power of the displacement and one further power for the weight translation. -/
theorem remainder_weighted {f : E2 → ℝ} (hf : ContDiff ℝ 4 f) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ k ≤ 4, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ A * decay x) (a : E2) :
    Integrable (remainder f a) ∧ Integrable (fun x => (1 + ‖x‖) * |remainder f a x|) ∧
    (∫ x, (1 + ‖x‖) * |remainder f a x|) ≤
      768 * A * ‖a‖ ^ 4 * (1 + ‖a‖) * ∫ x : E2, (1 + ‖x‖) * decay x := by
  let M := 256 * A * ‖a‖ ^ 4
  let G : E2 → ℝ := fun x => M * ((1 + ‖x‖) * decay x +
    (1 + ‖x‖) * decay (x+a) + (1 + ‖x‖) * decay (x-a))
  have hp := weighted_translate_decay a
  have hn := weighted_translate_decay (-a)
  simp only [← sub_eq_add_neg, norm_neg] at hn
  have hG : Integrable G :=
    ((integrable_weighted_decay.add hp.1).add hn.1).const_mul M
  have hbound (x : E2) : (1 + ‖x‖) * |remainder f a x| ≤ G x := by
    calc
      _ ≤ (1 + ‖x‖) * (M * (decay x + decay (x+a) + decay (x-a))) :=
        mul_le_mul_of_nonneg_left (remainder_pointwise hf hA hb x a) (by positivity)
      _ = _ := by dsimp [G]; ring
  have hc := continuous_remainder hf a
  have hcont : Continuous (fun x => (1 + ‖x‖) * |remainder f a x|) := by fun_prop
  have hw : Integrable (fun x => (1 + ‖x‖) * |remainder f a x|) :=
    hG.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hbound x)
  have hi : Integrable (remainder f a) := hw.mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [norm_nonneg x]))
  refine ⟨hi, hw, (integral_mono hw hG hbound).trans ?_⟩
  unfold G
  have hi' : Integrable (fun x : E2 => (1 + ‖x‖) * decay x + (1 + ‖x‖) * decay (x+a)) :=
    integrable_weighted_decay.add hp.1
  rw [integral_const_mul, integral_add hi' hn.1, integral_add integrable_weighted_decay hp.1]
  have hI : 0 ≤ ∫ x : E2, (1 + ‖x‖) * decay x := integral_nonneg fun x =>
    mul_nonneg (by positivity) (decay_nonneg x)
  calc
    _ ≤ M * (3 * ((1 + ‖a‖) * ∫ x : E2, (1 + ‖x‖) * decay x)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [M]; positivity)
      linarith [hp.2, hn.2, mul_nonneg (norm_nonneg a) hI]
    _ = _ := by dsimp [M]; ring

end SigmaModel.FieldKineticWeight
