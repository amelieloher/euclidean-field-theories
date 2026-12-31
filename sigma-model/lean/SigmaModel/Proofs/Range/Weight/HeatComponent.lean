module

public import SigmaModel.Proofs.Range.Weight.TimeIntegral
public import SigmaModel.Proofs.Range.Weight.Restriction

/-! RelaxHeatComponent, P2:L6554 and L6570. Restrict the Bochner integral
to the desired labels, then apply the weighted estimate and time Cauchy–Schwarz. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.RangeWeight

private theorem weighted_mask_bound {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {μ : Measure (Config ι n)}
    (A : Finset ι) (d : FormL2 μ) (w : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ∀ x, 0 ≤ w x) (hab : ∀ x ∈ A, a ≤ b * w x) :
    ENNReal.ofReal ‖formRestrict A ((a : ℂ) • d)‖ ≤ ENNReal.ofReal b *
      (rangeWeightedNorm w d ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
  have hm : Measurable (fun z : Config ι n × ι =>
      ENNReal.ofReal (‖w z.2 • d z‖ ^ 2)) :=
    ((((measurable_of_countable w).comp measurable_snd).smul
      (Lp.stronglyMeasurable d).measurable).norm.pow_const 2).ennreal_ofReal
  have hs : ENNReal.ofReal (‖formRestrict A ((a : ℂ) • d)‖ ^ 2) ≤
      ENNReal.ofReal (b ^ 2) * rangeWeightedNorm w d ^ 2 := by
    rw [lp_sq_integral, weighted_sq_integral, ← lintegral_const_mul _ hm]
    apply lintegral_mono_ae
    filter_upwards [formRestrict_ae A ((a : ℂ) • d), Lp.coeFn_smul (a : ℂ) d]
      with z hm hsm
    rw [hm]
    by_cases hz : z.2 ∈ A
    · rw [Set.indicator_of_mem (show z ∈ Prod.snd ⁻¹' (A : Set ι) from hz),
        hsm, Pi.smul_apply, norm_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg (hw _),
        ← ENNReal.ofReal_mul (sq_nonneg b)]
      apply ENNReal.ofReal_le_ofReal
      have hle := mul_le_mul_of_nonneg_right (hab z.2 hz) (norm_nonneg (d z))
      calc
        _ ≤ (b * w z.2 * ‖d z‖) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
        _ = _ := by ring
    · rw [Set.indicator_of_notMem (show z ∉ Prod.snd ⁻¹' (A : Set ι) from hz),
        norm_zero]
      simp
  have hs' := ENNReal.rpow_le_rpow hs (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rwa [ENNReal.ofReal_pow (norm_nonneg _) 2, sq_pow_half,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_pow hb, sq_pow_half] at hs'

private theorem component_weight {c h ell v s t : ℝ} (hc : 0 ≤ c) (hell : 0 < ell)
    {r : ℕ} (hs : s ≤ r) :
    Real.exp (-v * t) ≤ Real.exp (-(c * s / (2 * ell))) *
      Real.exp (-(c * h * t / 2)) *
      Real.exp (c * h * t / 2 + c * (r : ℝ) / (2 * ell) - v * t) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc)
    (by positivity : 0 ≤ 2 * ell)
  linarith

end SigmaModel.RangeWeight

namespace SigmaModel

open RangeWeight

theorem RelaxHeatComponent.proof : RelaxHeatComponent.Stmt := by
  intro ι _ _ _ n μ c C h ell v hc hC hh hell hv r F U hU hE hI A s hs hsep
  let B := Real.exp (-(c * s / (2 * ell)))
  let E := relaxWeightedEnergy r c h ell v U
  let P := fun t : ℝ => ENNReal.ofReal (Real.exp (-(c * h * t / 2)))
  let L : FormL2 μ →L[ℂ] FormL2 μ := formRestrictCLM A
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  let J := fun t : ℝ => ‖L ((Real.exp (-v * t) : ℂ) • U t)‖
  have hJi : Integrable J ν := (L.integrable_comp hI).norm
  have hm : AEMeasurable E ν := energy_aemeasurable r c h ell v U hU.1
  have hp : Measurable P := by dsimp [P]; fun_prop
  have hpint : (∫⁻ t, P t ^ (2 : ℕ) ∂ν) = ENNReal.ofReal ((c * h)⁻¹) := by
    have hch : 0 < c * h := mul_pos hc hh
    have hfun (t : ℝ) : P t ^ (2 : ℕ) = ENNReal.ofReal (Real.exp (-(c * h) * t)) := by
      dsimp [P]
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _) 2, pow_two, ← Real.exp_add]
      congr 2
      ring
    simp_rw [hfun]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hch) 0)
      (Eventually.of_forall fun t => Real.exp_nonneg _),
      integral_exp_mul_Ioi (neg_neg_of_pos hch)]
    simp
  have hbound : (∫⁻ t, ENNReal.ofReal (J t) ∂ν) ≤
      ENNReal.ofReal (B * (√((c * h)⁻¹) * (√C * ‖F‖))) := by
    calc
      _ ≤ ∫⁻ t, ENNReal.ofReal B * (P t * E t ^ (1 / 2 : ℝ)) ∂ν := by
        apply lintegral_mono
        intro t
        have hpoint := weighted_mask_bound A (U t)
          (fun x => Real.exp (c * h * t / 2 + c * (r x : ℝ) / (2 * ell) - v * t))
          (a := Real.exp (-v * t)) (b := B * Real.exp (-(c * h * t / 2)))
          (by positivity) (by dsimp [B]; positivity) (fun _ => Real.exp_nonneg _)
          (fun x hx => component_weight hc.le hell (hsep x hx))
        rw [ENNReal.ofReal_mul (by dsimp [B]; positivity : 0 ≤ B), mul_assoc] at hpoint
        exact hpoint
      _ = ENNReal.ofReal B * ∫⁻ t, P t * E t ^ (1 / 2 : ℝ) ∂ν :=
        lintegral_const_mul'' _ (hp.aemeasurable.mul (hm.pow_const _))
      _ ≤ ENNReal.ofReal B * ((∫⁻ t, P t ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ) *
          (∫⁻ t, E t ∂ν) ^ (1 / 2 : ℝ)) := by
        gcongr
        simpa only [half_pow_sq] using lintegral_two_cs hp.aemeasurable
          (hm.pow_const (1 / 2 : ℝ))
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal ((c * h)⁻¹) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (C * ‖F‖ ^ 2) ^ (1 / 2 : ℝ)) := by
        rw [hpint]
        gcongr
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← Real.sqrt_eq_rpow, ofReal_sqrt_square C _ hC.le (norm_nonneg _),
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_mul (by dsimp [B]; positivity)]
  have hJint : (∫ t, J t ∂ν) ≤ B * (√((c * h)⁻¹) * (√C * ‖F‖)) :=
    (integrable_integral_le_of_lintegral hJi.1
      (Eventually.of_forall fun _ => norm_nonneg _) (by dsimp [B]; positivity) hbound).2
  have hnorm : ‖formRestrict A (∫ t in Set.Ioi (0 : ℝ),
      (Real.exp (-v * t) : ℂ) • U t)‖ ≤ B * (√((c * h)⁻¹) * (√C * ‖F‖)) := by
    change ‖L (∫ t, (Real.exp (-v * t) : ℂ) • U t ∂ν)‖ ≤ _
    rw [← L.integral_comp_comm hI]
    exact (norm_integral_le_integral_norm _).trans hJint
  have hcoef : √h * (√((c * h)⁻¹) * √C) = √(C / c) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ (c * h)⁻¹),
      ← Real.sqrt_mul hh.le]
    congr 1
    field_simp [ne_of_gt hc, ne_of_gt hh]
  calc
    _ ≤ √h * (B * (√((c * h)⁻¹) * (√C * ‖F‖))) :=
      mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
    _ = (√h * (√((c * h)⁻¹) * √C)) * B * ‖F‖ := by ring
    _ = _ := by rw [hcoef]

end SigmaModel
