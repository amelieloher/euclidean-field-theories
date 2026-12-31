module

public import SigmaModel.Proofs.FieldLimit.Weights.JetBounds

/-! # Weighted profile estimates for FieldWeightCovariance (L7892, L7964). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldWeightCovariance

private noncomputable def decay (x : E2) : ℝ := ((1 + ‖x‖) ^ 4)⁻¹

private theorem decay_nonneg (x : E2) : 0 ≤ decay x := by
  unfold decay
  positivity

private theorem integrable_decay : Integrable decay := by
  have hi : Integrable (fun x : E2 => (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num [E2])
  convert hi using 1
  ext x
  rw [decay, Real.rpow_neg (by positivity), ← Real.rpow_natCast]
  norm_num

/-- The two terms in the first-order weighted jet bound the profile and its derivative. -/
theorem first_jet_bounds {f : E2 → ℝ} (hf : fieldJet 1 f < ⊤) (x : E2) :
    |f x| ≤ (fieldJet 1 f).toReal / (1 + ‖x‖) ^ 8 ∧
    ‖fderiv ℝ f x‖ ≤ (fieldJet 1 f).toReal / (1 + ‖x‖) ^ 8 := by
  constructor
  · rw [le_div_iff₀ (by positivity), mul_comm]
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      fieldJet_pointwise (k := 0) (by decide) hf x
  · rw [le_div_iff₀ (by positivity), mul_comm]
    simpa only [norm_iteratedFDeriv_one] using fieldJet_pointwise (k := 1) le_rfl hf x

/-- Finite weighted first jets control the absolute integral, uniform values and
the integral of the derivative square. -/
theorem profile_controls :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : E2 → ℝ), ContDiff ℝ 1 f → fieldJet 1 f < ⊤ →
      ∀ A : ℝ, (fieldJet 1 f).toReal ≤ A →
        Integrable f ∧ (∀ x, |f x| ≤ A) ∧
        Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) ∧
        (∫ x, ‖fderiv ℝ f x‖ ^ 2) ≤ K * A ^ 2 := by
  let I := ∫ x : E2, ((1 + ‖x‖) ^ 8)⁻¹
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  refine ⟨1 + I, by linarith, ?_⟩
  intro f hf hj A hA
  have hf₀ (x : E2) : (1 + ‖x‖) ^ 8 * ‖f x‖ ≤ A := by
    simpa only [norm_iteratedFDeriv_zero] using
      (fieldJet_pointwise (k := 0) (by decide) hj x).trans hA
  have hf₁ (x : E2) : (1 + ‖x‖) ^ 8 * ‖fderiv ℝ f x‖ ≤ A := by
    simpa only [norm_iteratedFDeriv_one] using
      (fieldJet_pointwise (k := 1) le_rfl hj x).trans hA
  have hi := (fieldDecay_integral_bound hf.continuous hf₀).1
  obtain ⟨hd, hdub⟩ := fieldDecay_square_bound (hf.continuous_fderiv one_ne_zero) hf₁
  refine ⟨hi, ?_, hd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0), ?_⟩
  · intro x
    have hw : 1 ≤ (1 + ‖x‖) ^ 8 := one_le_pow₀ (by linarith [norm_nonneg x])
    rw [← Real.norm_eq_abs]
    exact (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (norm_nonneg (f x)) :
        ‖f x‖ ≤ (1 + ‖x‖) ^ 8 * ‖f x‖).trans (hf₀ x)
  · exact hdub.trans (by nlinarith [sq_nonneg A])

private theorem cutoff_tail_pointwise {ζ f : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    (hj : fieldJet 1 f < ⊤) {m : ℝ} (hm : 1 ≤ m) (x : E2) :
    |(1 - ζ (m⁻¹ • x)) * f x| ≤ (fieldJet 1 f).toReal / m ^ 2 * decay x := by
  have hm₀ : 0 < m := by linarith
  have hA : 0 ≤ (fieldJet 1 f).toReal := ENNReal.toReal_nonneg
  by_cases hx : ‖x‖ ≤ m
  · have hz : ζ (m⁻¹ • x) = 1 := by
      apply hζ.one
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm₀.le)]
      calc
        _ ≤ m⁻¹ * m := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hm₀.le)
        _ = 1 := inv_mul_cancel₀ hm₀.ne'
    rw [hz, sub_self, zero_mul, abs_zero]
    exact mul_nonneg (div_nonneg hA (sq_nonneg _)) (decay_nonneg x)
  · have hz := hζ.unitInterval (m⁻¹ • x)
    have hw : m ^ 2 ≤ (1 + ‖x‖) ^ 4 := by
      have h₁ : m ^ 2 ≤ (1 + ‖x‖) ^ 2 :=
        pow_le_pow_left₀ hm₀.le (by linarith [lt_of_not_ge hx]) 2
      exact h₁.trans (pow_le_pow_right₀ (by linarith [norm_nonneg x]) (by decide))
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hz.2)]
    calc
      _ ≤ 1 * |f x| := mul_le_mul_of_nonneg_right (by linarith [hz.1]) (abs_nonneg _)
      _ = |f x| := one_mul _
      _ ≤ (fieldJet 1 f).toReal / (1 + ‖x‖) ^ 8 := (first_jet_bounds hj x).1
      _ ≤ _ := by
        unfold decay
        rw [← div_eq_mul_inv, div_div]
        apply div_le_div_of_nonneg_left hA (by positivity)
        calc
          _ ≤ (1 + ‖x‖) ^ 4 * (1 + ‖x‖) ^ 4 :=
            mul_le_mul_of_nonneg_right hw (by positivity)
          _ = _ := by ring

/-- The discarded tail in the mass-preserving localization has an absolute
integral of order m⁻². -/
theorem localization_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ (ζ h : E2 → ℝ), IsFieldCutoff ζ → IsAnchorWeight h →
      ∀ (m : ℝ), 1 ≤ m → ∀ (f : E2 → ℝ), Continuous f → fieldJet 1 f < ⊤ →
        Integrable (fun x => fieldLocalize ζ h m f x - f x) ∧
        (∫ x, |fieldLocalize ζ h m f x - f x|) ≤ K * (fieldJet 1 f).toReal / m ^ 2 := by
  let K := 2 * (1 + ∫ x, decay x)
  have hK : 0 < K := by
    dsimp [K]
    have h : 0 ≤ ∫ x, decay x := integral_nonneg fun x => decay_nonneg x
    linarith
  refine ⟨K, hK, ?_⟩
  intro ζ h hζ hh m hm f hf hj
  let t := fun x => (1 - ζ (m⁻¹ • x)) * f x
  let c := ∫ x, t x
  have hscale : Continuous (fun x : E2 => m⁻¹ • x) := by fun_prop
  have hcut : Continuous (fun x : E2 => ζ (m⁻¹ • x)) :=
    hζ.smooth.continuous.comp hscale
  have ht : Continuous t := by
    dsimp [t]
    exact (continuous_const.sub hcut).mul hf
  have hti : Integrable t :=
    (integrable_decay.const_mul ((fieldJet 1 f).toReal / m ^ 2)).mono'
      ht.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using cutoff_tail_pointwise hζ hj hm x)
  have htail : (∫ x, |t x|) ≤ (fieldJet 1 f).toReal / m ^ 2 * ∫ x, decay x := by
    rw [← integral_const_mul]
    exact integral_mono hti.abs (integrable_decay.const_mul _)
      (fun x => cutoff_tail_pointwise hζ hj hm x)
  have hhi : Integrable h := by
    by_contra hn
    have he := hh.integral
    rw [integral_undef hn] at he
    norm_num at he
  have hdiff (x : E2) : fieldLocalize ζ h m f x - f x = -t x + c * h x := by
    unfold fieldLocalize
    dsimp [t, c]
    ring
  have hdi : Integrable (fun x => fieldLocalize ζ h m f x - f x) := by
    simp_rw [hdiff]
    exact hti.neg.add (hhi.const_mul c)
  refine ⟨hdi, ?_⟩
  calc
    _ ≤ ∫ x, (|t x| + |c| * h x) := by
      refine integral_mono hdi.abs (hti.abs.add (hhi.const_mul _)) fun x => ?_
      rw [hdiff]
      simpa only [abs_neg, abs_mul, abs_of_nonneg (hh.nonneg x)] using
        abs_add_le (-t x) (c * h x)
    _ = (∫ x, |t x|) + |c| := by
      rw [integral_add hti.abs (hhi.const_mul _), integral_const_mul, hh.integral, mul_one]
    _ ≤ 2 * ∫ x, |t x| := by
      have hc : |c| ≤ ∫ x, |t x| := abs_integral_le_integral_abs
      linarith
    _ ≤ 2 * ((fieldJet 1 f).toReal / m ^ 2 * ∫ x, decay x) := by gcongr
    _ ≤ _ := by
      dsimp [K]
      have ha : 0 ≤ (fieldJet 1 f).toReal / m ^ 2 :=
        div_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      calc
        _ = 2 * (∫ x, decay x) * ((fieldJet 1 f).toReal / m ^ 2) := by ring
        _ ≤ 2 * (1 + ∫ x, decay x) * ((fieldJet 1 f).toReal / m ^ 2) := by gcongr; linarith
        _ = _ := by ring

end SigmaModel.FieldWeightCovariance
