module

public import SigmaModel.Proofs.Range.Weight.TimeIntegral

/-! RelaxHeatCross, P2:L6596–6611. Apply Cauchy–Schwarz over the
configuration and site variables, and then over positive heat times. -/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace SigmaModel.RangeWeight

private theorem weighted_inner_bound {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {μ : Measure (Config ι n)}
    (U V : FormL2 μ) (w w' : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, 0 ≤ w' x)
    (h : ∀ x, a ≤ b * w x * w' x) :
    ENNReal.ofReal (a * ‖⟪V, U⟫_ℂ‖) ≤
      ENNReal.ofReal b * (rangeWeightedNorm w U ^ (2 : ℕ)) ^ (1 / 2 : ℝ) *
        (rangeWeightedNorm w' V ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
  let F := fun z : Config ι n × ι => ENNReal.ofReal ‖w z.2 • U z‖
  let G := fun z : Config ι n × ι => ENNReal.ofReal ‖w' z.2 • V z‖
  have hF : Measurable F :=
    ((((measurable_of_countable w).comp measurable_snd).smul
      (Lp.stronglyMeasurable U).measurable).norm).ennreal_ofReal
  have hG : Measurable G :=
    ((((measurable_of_countable w').comp measurable_snd).smul
      (Lp.stronglyMeasurable V).measurable).norm).ennreal_ofReal
  have hFG : Measurable (fun z => F z * G z) := hF.mul hG
  have hinner : ENNReal.ofReal ‖⟪V, U⟫_ℂ‖ ≤
      ∫⁻ z, ENNReal.ofReal ‖⟪V z, U z⟫_ℂ‖ ∂μ.prod Measure.count := by
    rw [L2.inner_def]
    simpa only [ofReal_norm] using
      enorm_integral_le_lintegral_enorm (μ := μ.prod Measure.count)
        (fun z => ⟪V z, U z⟫_ℂ)
  have hm : Measurable (fun z : Config ι n × ι =>
      ENNReal.ofReal ‖⟪V z, U z⟫_ℂ‖) :=
    (continuous_inner.measurable.comp ((Lp.stronglyMeasurable V).measurable.prodMk
      (Lp.stronglyMeasurable U).measurable)).norm.ennreal_ofReal
  calc
    _ ≤ ENNReal.ofReal a *
        ∫⁻ z, ENNReal.ofReal ‖⟪V z, U z⟫_ℂ‖ ∂μ.prod Measure.count := by
      rw [ENNReal.ofReal_mul ha]
      gcongr
    _ ≤ ENNReal.ofReal b * ∫⁻ z, F z * G z ∂μ.prod Measure.count := by
      rw [← lintegral_const_mul _ hm, ← lintegral_const_mul _ hFG]
      apply lintegral_mono
      intro z
      dsimp [F, G]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hw z.2),
        Real.norm_of_nonneg (hw' z.2), ← ENNReal.ofReal_mul ha,
        ← ENNReal.ofReal_mul (mul_nonneg (hw _) (norm_nonneg _)), ← ENNReal.ofReal_mul hb]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ a * (‖V z‖ * ‖U z‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) ha
        _ ≤ (b * w z.2 * w' z.2) * (‖V z‖ * ‖U z‖) :=
          mul_le_mul_of_nonneg_right (h z.2) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [mul_assoc, weighted_sq_integral, weighted_sq_integral]
      gcongr
      simpa only [F, G, ← ENNReal.ofReal_pow (norm_nonneg _) 2] using
        lintegral_two_cs (ν := μ.prod Measure.count) hF.aemeasurable hG.aemeasurable

private theorem cross_weight {c h ell v s S u : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hell : 0 < ell) (ht : S / 2 ≤ u) {r r' : ℕ} (hs : s ≤ (r : ℝ) + r') :
    Real.exp (-2 * v * u) ≤
      Real.exp (-(c * s / (2 * ell)) - c * h * S / 2) *
      Real.exp (c * h * u / 2 + c * (r : ℝ) / (2 * ell) - v * u) *
      Real.exp (c * h * u / 2 + c * (r' : ℝ) / (2 * ell) - v * u) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left ht (mul_nonneg hc hh)
  have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc)
    (by positivity : 0 ≤ 2 * ell)
  rw [mul_add, add_div] at h2
  linarith

end SigmaModel.RangeWeight

namespace SigmaModel

open RangeWeight

theorem RelaxHeatCross.proof : RelaxHeatCross.Stmt := by
  intro ι _ _ _ n μ c C h ell v hc hC hh hell hv r r' F G U V hU hV hEU hEV
    s S hS hs hsep
  let B := Real.exp (-(c * s / (2 * ell)) - c * h * S / 2)
  let J := fun u : ℝ => Real.exp (-2 * v * u) * ‖⟪V u, U u⟫_ℂ‖
  let E := relaxWeightedEnergy r c h ell v U
  let E' := relaxWeightedEnergy r' c h ell v V
  let ν := volume.restrict (Set.Ioi (S / 2))
  have hsub : Set.Ioi (S / 2) ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    exact lt_of_le_of_lt (by linarith) hu
  have hν : ν ≤ volume.restrict (Set.Ioi 0) := Measure.restrict_mono hsub le_rfl
  have hm := (energy_aemeasurable r c h ell v U hU.1).mono_measure hν
  have hm' := (energy_aemeasurable r' c h ell v V hV.1).mono_measure hν
  have hJ : AEStronglyMeasurable J ν :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hV.1.mono hsub).inner (hU.1.mono hsub)).norm).aestronglyMeasurable measurableSet_Ioi
  have hnon (u : ℝ) : 0 ≤ J u := by dsimp [J]; positivity
  have hbound : (∫⁻ u, ENNReal.ofReal (J u) ∂ν) ≤
      ENNReal.ofReal (C * B * ‖F‖ * ‖G‖) := by
    calc
      _ ≤ ∫⁻ u, ENNReal.ofReal B * (E u ^ (1 / 2 : ℝ) * E' u ^ (1 / 2 : ℝ)) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hpoint := weighted_inner_bound (U u) (V u)
          (fun x => Real.exp (c * h * u / 2 + c * (r x : ℝ) / (2 * ell) - v * u))
          (fun x => Real.exp (c * h * u / 2 + c * (r' x : ℝ) / (2 * ell) - v * u))
          (a := Real.exp (-2 * v * u)) (b := B) (by positivity) (by dsimp [B]; positivity)
          (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
          (fun x => cross_weight hc.le hh.le hell (le_of_lt hu) (hsep x))
        simpa only [J, E, E', relaxWeightedEnergy, mul_assoc] using hpoint
      _ = ENNReal.ofReal B * ∫⁻ u, E u ^ (1 / 2 : ℝ) * E' u ^ (1 / 2 : ℝ) ∂ν :=
        lintegral_const_mul'' _ ((hm.pow_const (1 / 2 : ℝ)).mul (hm'.pow_const _))
      _ ≤ ENNReal.ofReal B * ((∫⁻ u, E u ∂ν) ^ (1 / 2 : ℝ) *
          (∫⁻ u, E' u ∂ν) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact lintegral_half_cs hm hm'
      _ ≤ ENNReal.ofReal B *
          (ENNReal.ofReal (C * ‖F‖ ^ 2) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (C * ‖G‖ ^ 2) ^ (1 / 2 : ℝ)) := by
        gcongr
        · exact (lintegral_mono' hν le_rfl).trans hEU
        · exact (lintegral_mono' hν le_rfl).trans hEV
      _ = _ := by
        rw [ofReal_sqrt_square C _ hC.le (norm_nonneg _),
          ofReal_sqrt_square C _ hC.le (norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ √C * ‖F‖),
          ← ENNReal.ofReal_mul (by dsimp [B]; positivity)]
        congr 1
        calc
          _ = B * (√C) ^ 2 * ‖F‖ * ‖G‖ := by ring
          _ = _ := by rw [Real.sq_sqrt hC.le]; ring
  obtain ⟨hJi, hJint⟩ := integrable_integral_le_of_lintegral hJ
    (Eventually.of_forall hnon) (by dsimp [B]; positivity) hbound
  have heq (t : ℝ) : J (t * (1 / 2)) =
      Real.exp (-v * t) * ‖⟪V (t / 2), U (t / 2)⟫_ℂ‖ := by
    dsimp [J]
    ring_nf
  have hscale : IntegrableOn (fun t => J (t * (1 / 2))) (Set.Ioi S) :=
    (integrableOn_Ioi_comp_mul_right_iff J S (by norm_num : (0 : ℝ) < 1 / 2)).2
      (by rw [show S * (1 / 2) = S / 2 by ring]; exact hJi)
  refine ⟨by simpa only [heq] using hscale, ?_⟩
  simp only [← heq]
  rw [integral_comp_mul_right_Ioi J S (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [show S * (1 / 2) = S / 2 by ring]
  norm_num only [one_div, inv_inv, smul_eq_mul]
  calc
    _ ≤ 2 * (C * B * ‖F‖ * ‖G‖) :=
      mul_le_mul_of_nonneg_left hJint (by norm_num)
    _ = _ := by dsimp [B]; ring

end SigmaModel
