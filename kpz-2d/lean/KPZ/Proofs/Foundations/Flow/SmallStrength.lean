module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Foundations.Value
import KPZ.Proofs.Foundations.Flow.SmallStrength.Pairing
import KPZ.Proofs.Foundations.Flow.SmallStrength.Stationarity
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import KPZ.Proofs.Common.Cell

/-!
# Small-strength moments of the stationary height

The two-point estimate of Step 1 of the proof of Lemma 7.1 gives a pointwise moment after applying
Jensen's inequality to the spatial average of the height difference.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

private theorem average_exp_difference {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {μ : Measure Height} [IsProbabilityMeasure μ]
    (hmean : ∀ᵐ h : Height ∂μ, cellMean l h = 0) (a : ℝ) (x : Plane) (K : ℝ≥0∞)
    (hpair : ∀ y : Plane, (∫⁻ h, ENNReal.ofReal (Real.exp (a * (h x - h y))) ∂μ) ≤ K) :
    (∫⁻ h, ENNReal.ofReal (Real.exp (a * h x)) ∂μ) ≤ K := by
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  let V := volume (cell l)
  have hV : V = l ^ 2 := by
    conv_lhs => rw [show V = volume (cell l) from rfl, ← ENNReal.ofReal_toReal hlt.ne]
    rw [Tools.volume_cell hL, ENNReal.ofReal_toReal hlt.ne]
  have hV0 : V ≠ 0 := hV ▸ pow_ne_zero _ hl.ne'
  have hVt : V ≠ ⊤ := hV ▸ ENNReal.pow_ne_top hlt.ne
  let ν : Measure Plane := V⁻¹ • volume.restrict (cell l)
  let : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hV0 hVt⟩
  let G (q : Height × Plane) := ENNReal.ofReal (Real.exp (a * (q.1 x - q.1 q.2)))
  have hG : Measurable G := by
    exact (show Continuous G by
      exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul
          (((continuous_eval_const x).comp continuous_fst).sub continuous_eval)))).measurable
  calc
    _ ≤ ∫⁻ h, ∫⁻ y, G (h, y) ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hmean] with h hh
      have int_cont (f : Plane → ℝ) (hf : Continuous f) : Integrable f ν := by
        apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr hV0)
        exact (hf.continuousOn.integrableOn_compact (μ := volume)
          (isCompact_closedBall (0 : Plane) l.toReal)).mono_set (KPZ.cell_subset_ball hl hlt)
      have hi := int_cont h h.continuous
      have hz : (∫ y, h y ∂ν) = 0 := by
        rw [integral_smul_measure, ENNReal.toReal_inv, hV, ENNReal.toReal_pow, smul_eq_mul]
        exact hh
      let f (y : Plane) := a * (h x - h y)
      have hf : Continuous f := by dsimp only [f]; fun_prop
      have hI := int_cont (Real.exp ∘ f) (Real.continuous_exp.comp hf)
      have havg : (∫ y, f y ∂ν) = a * h x := by
        rw [integral_const_mul, integral_sub (integrable_const _) hi, integral_const, hz,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_zero]
      have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all ν (fun _ => mem_univ _)) (int_cont f hf) hI
      rw [havg] at hJ
      exact (ENNReal.ofReal_le_ofReal hJ).trans_eq
        (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _ => (Real.exp_pos _).le)))
    _ = ∫⁻ y, ∫⁻ h, G (h, y) ∂μ ∂ν :=
      (lintegral_prod G hG.aemeasurable).symm.trans (lintegral_prod_symm' G hG)
    _ ≤ ∫⁻ _ : Plane, K ∂ν := lintegral_mono hpair
    _ = _ := by simp

private theorem point_rpow_le_exp {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (z : ℝ) :
    |z| ^ p ≤ (p / a) ^ p * (Real.exp (a * z) + Real.exp (a * (-z))) := by
  have hpa : 0 ≤ p / a := (div_pos hp ha).le
  have hnon : 0 ≤ a * |z| / p := by positivity
  have he : a * |z| / p ≤ Real.exp (a * |z| / p) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have habs : Real.exp (a * |z|) ≤ Real.exp (a * z) + Real.exp (a * (-z)) := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hz]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  calc
    |z| ^ p = (p / a) ^ p * (a * |z| / p) ^ p := by
      rw [← Real.mul_rpow hpa hnon]
      congr 1
      field_simp
    _ ≤ (p / a) ^ p * Real.exp (a * |z| / p) ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnon he hp.le) (Real.rpow_nonneg hpa _)
    _ = (p / a) ^ p * Real.exp (a * |z|) := by
      rw [← Real.exp_mul, div_mul_cancel₀ _ hp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg hpa _)

/-- The stationary law has pointwise moments of order `√v`. -/
public theorem stationarySmallStrength_of (h2 : ValueDriftCentres.Stmt)
    (h5 : StationaryKernel.Stmt) : StationarySmallStrength.Stmt := by
  intro η d l hd hdl hlt p hp
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨B, c, hB, hc, hpair⟩ := SmallStrengthProof.pairing_decay η hd hdl hlt
  let scale := min 1 (c / (2 * B))
  have hscale : 0 < scale := lt_min zero_lt_one (div_pos hc (by positivity))
  let M := 2 * Real.exp 1
  let C := (p / scale) * (2 * M) ^ (1 / p)
  refine ⟨C, ?_⟩
  intro v hv hv1 μ hμ x
  let a := scale / Real.sqrt v
  have hs := Real.sqrt_pos.mpr hv
  have ha : 0 < a := div_pos hscale hs
  have hsq := Real.sq_sqrt hv.le
  have hscale1 : scale ≤ 1 := min_le_left _ _
  have hscalec : scale * (2 * B) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hav : a * v = scale * Real.sqrt v := by
    dsimp only [a]
    calc
      _ = (scale / Real.sqrt v) * Real.sqrt v ^ 2 :=
        congrArg (fun w => (scale / Real.sqrt v) * w) hsq.symm
      _ = _ := by field_simp
  have haav : a ^ 2 * v = scale ^ 2 := by
    dsimp only [a]
    calc
      _ = (scale / Real.sqrt v) ^ 2 * Real.sqrt v ^ 2 :=
        congrArg (fun w => (scale / Real.sqrt v) ^ 2 * w) hsq.symm
      _ = _ := by field_simp
  have hr : (a ^ 2 + |a|) * B * v ≤ c := by
    rw [abs_of_pos ha, mul_comm _ B, mul_assoc, add_mul, haav, hav]
    calc
      _ ≤ B * (scale * 1 + scale * 1) := by
        gcongr
        · nlinarith only [mul_nonneg hscale.le (sub_nonneg.mpr hscale1)]
        · exact Real.sqrt_le_one.mpr hv1
      _ = scale * (2 * B) := by ring
      _ ≤ c := hscalec
  obtain ⟨Ω, mΩ, P, ξ₀, hP, hξ₀⟩ := whiteNoiseExists l hl
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure P := hP
  obtain ⟨ξ, hξ, _⟩ := regularVersion l Ω P ξ₀ hξ₀
  let _ : IsProbabilityMeasure μ := hμ.1
  have hdiff (x y : Plane) :
      (∫⁻ h, ENNReal.ofReal (Real.exp (a * (h x - h y))) ∂μ) ≤ ENNReal.ofReal M :=
    SmallStrengthProof.stationary_exp_difference h2 h5 hd hv.le hdl hlt hξ hB.le hc
      (hpair v hv.le) ha.le hr hμ x y
  have hmean := hμ.2.1.mono fun _ hh => hh.2
  have hpos := average_exp_difference hl hlt hmean a x (ENNReal.ofReal M) (hdiff x)
  have hneg : (∫⁻ h, ENNReal.ofReal (Real.exp (a * (-h x))) ∂μ) ≤ ENNReal.ofReal M := by
    have H := average_exp_difference hl hlt hmean (-a) x (ENNReal.ofReal M) (fun y => by
      have he (h : Height) : (-a) * (h x - h y) = a * (h y - h x) := by ring
      simpa only [he] using hdiff y x)
    simpa only [neg_mul, mul_neg] using H
  have hM : 0 ≤ M := by positivity
  let R := (p / a) ^ p
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg hp0.le ha.le) _
  let f (h : Height) := ENNReal.ofReal (Real.exp (a * h x))
  let g (h : Height) := ENNReal.ofReal (Real.exp (a * (-h x)))
  have hf : Measurable f := (measurable_const.mul (continuous_eval_const x).measurable).exp.ennreal_ofReal
  calc
    _ ≤ ∫⁻ h, ENNReal.ofReal R * (f h + g h) ∂μ := by
      apply lintegral_mono
      intro h
      dsimp only [f, g]
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul hR]
      exact ENNReal.ofReal_le_ofReal (point_rpow_le_exp hp0 ha (h x))
    _ = ENNReal.ofReal R * ((∫⁻ h, f h ∂μ) + ∫⁻ h, g h ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hf g]
    _ ≤ ENNReal.ofReal (R * (2 * M)) := by
      rw [two_mul, ENNReal.ofReal_mul hR, ENNReal.ofReal_add hM hM]
      exact mul_le_mul' le_rfl (add_le_add hpos hneg)
    _ = _ := by
      have hpa : p / a = p / scale * Real.sqrt v := by
        dsimp only [a]
        field_simp
      congr 1
      dsimp only [C, R]
      rw [hpa, mul_right_comm (p / scale), Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity : 0 ≤ 2 * M),
        one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one,
        Real.mul_rpow (div_nonneg hp0.le hscale.le) (Real.sqrt_nonneg v)]

end KPZ.Foundations
