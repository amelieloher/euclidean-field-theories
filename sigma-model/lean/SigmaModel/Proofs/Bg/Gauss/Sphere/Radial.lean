module

public import SigmaModel.Statements.Bg.Gauss.SphereChart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Radial change of variables for `SphereExpChart` (L1421–L1424)

Use polar coordinates in the tangent plane, then change the radius by `r ↦ sin r`.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace SigmaModel.Bg.SphereRadial

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Polar

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [(volume : Measure E).IsAddHaarMeasure]

private theorem lintegral_polar [Nontrivial E] {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z =
      ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • (u : E)))
        ∂(volume : Measure E).toSphere := by
  let h := homeomorphUnitSphereProd E
  let μ : Measure E := volume
  have hpres := μ.measurePreserving_homeomorphUnitSphereProd
  have hfun : Measurable fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) =>
      f ((p.2 : ℝ) • (p.1 : E)) :=
    hf.comp ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst))
  calc
    ∫⁻ z, f z = ∫⁻ z in ({0} : Set E)ᶜ, f z := by rw [restrict_compl_singleton]
    _ = ∫⁻ z : ↑(({0} : Set E)ᶜ), f (z : E) ∂μ.comap Subtype.val := by
      have hs := setLIntegral_subtype (μ := μ) (measurableSet_singleton (0 : E)).compl univ f
      simpa only [Measure.restrict_univ, image_univ, Subtype.range_coe] using hs.symm
    _ = ∫⁻ p, f ((p.2 : ℝ) • (p.1 : E))
          ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      rw [← hpres.lintegral_comp_emb h.measurableEmbedding]
      refine lintegral_congr fun z => congrArg f ?_
      rw [← homeomorphUnitSphereProd_symm_apply_coe E ((homeomorphUnitSphereProd E) z),
        Homeomorph.symm_apply_apply]
    _ = _ := by
      rw [lintegral_prod _ hfun.aemeasurable]
      refine lintegral_congr fun u => ?_
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
      · have hs := setLIntegral_subtype (μ := volume) measurableSet_Ioi
          (univ : Set (Ioi (0 : ℝ)))
          (fun r : ℝ => ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • (u : E)))
        simpa only [Measure.restrict_univ, image_univ, Subtype.range_coe, Pi.mul_apply] using hs
      · exact ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
      · change Measurable (fun r : Ioi (0 : ℝ) => f ((r : ℝ) • (u : E)))
        exact hf.comp (measurable_subtype_coe.smul_const _)

private theorem lintegral_polar_ball [Nontrivial E] (R : ℝ) {f : E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z in ball (0 : E) R, f z =
      ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          f (r • (u : E))) ∂(volume : Measure E).toSphere := by
  rw [← lintegral_indicator measurableSet_ball, lintegral_polar (hf.indicator measurableSet_ball)]
  refine lintegral_congr fun u => ?_
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r => ?_
  by_cases hr : 0 < r
  · have hn : ‖r • (u : E)‖ = r := by simp [norm_smul, Real.norm_of_nonneg hr.le]
    by_cases hR : r < R
    · rw [indicator_of_mem (show r ∈ Ioi 0 from hr),
        indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr, hR⟩),
        indicator_of_mem (show r • (u : E) ∈ ball 0 R by simpa [hn] using hR)]
    · rw [indicator_of_mem (show r ∈ Ioi 0 from hr),
        indicator_of_notMem (show r ∉ Ioo 0 R from fun h => hR h.2),
        indicator_of_notMem (show r • (u : E) ∉ ball 0 R by simpa [hn] using hR), mul_zero]
  · rw [indicator_of_notMem (show r ∉ Ioi 0 from hr),
      indicator_of_notMem (show r ∉ Ioo 0 R from fun h => hr h.1)]

end Polar

private theorem sin_image : Real.sin '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : r ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hr.1, Real.pi_pos], hr.2.le⟩
    have hπ : Real.pi / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], le_rfl⟩
    refine ⟨Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2, Real.pi_pos]), ?_⟩
    simpa using Real.strictMonoOn_sin hr' hπ hr.2
  · intro hy
    exact ⟨Real.arcsin y, ⟨Real.arcsin_pos.mpr hy.1, Real.arcsin_lt_pi_div_two.mpr hy.2⟩,
      Real.sin_arcsin (by linarith [hy.1]) hy.2.le⟩

private theorem sinc_mul_self (r : ℝ) : Real.sinc r * r = Real.sin r := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [Real.sinc_of_ne_zero hr, div_mul_cancel₀ _ hr]

private theorem cos_pos_on_chart {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < Real.pi / 2) :
    0 < Real.cos r :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h₁⟩

private theorem sqrt_one_sub_sin_sq {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < Real.pi / 2) :
    Real.sqrt (1 - Real.sin r ^ 2) = Real.cos r := by
  rw [show 1 - Real.sin r ^ 2 = Real.cos r ^ 2 by linarith [Real.sin_sq_add_cos_sq r],
    Real.sqrt_sq (cos_pos_on_chart h₀ h₁).le]

/-- The tangent-plane radius change from the exponential ball to the graph ball. -/
@[expose] def sincRadial (z : E) : E := Real.sinc ‖z‖ • z

theorem continuous_sincRadial : Continuous (sincRadial : E → E) :=
  (Real.continuous_sinc.comp continuous_norm).smul continuous_id

private theorem sincRadial_smul_sphere (u : sphere (0 : E) 1) {r : ℝ} (hr : 0 ≤ r) :
    sincRadial (r • (u : E)) = Real.sin r • (u : E) := by
  simp [sincRadial, norm_smul, Real.norm_of_nonneg hr, smul_smul, sinc_mul_self]

private theorem radial_weight_identity (m : ℕ) (c a : ℝ≥0∞) {r : ℝ}
    (hr : r ∈ Ioo 0 (Real.pi / 2)) :
    ENNReal.ofReal (Real.cos r) * (ENNReal.ofReal (Real.sin r ^ m) *
      (c * ENNReal.ofReal (Real.cos r)⁻¹ * a)) =
    ENNReal.ofReal (r ^ m) * (c * ENNReal.ofReal (Real.sinc r ^ m) * a) := by
  have hcos := cos_pos_on_chart hr.1.le hr.2
  have hcos_inv : ENNReal.ofReal (Real.cos r) * ENNReal.ofReal (Real.cos r)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hcos.le, mul_inv_cancel₀ hcos.ne', ENNReal.ofReal_one]
  have hpow : ENNReal.ofReal (Real.sin r ^ m) =
      ENNReal.ofReal (r ^ m) * ENNReal.ofReal (Real.sinc r ^ m) := by
    rw [← sinc_mul_self r, mul_comm (Real.sinc r) r, mul_pow,
      ENNReal.ofReal_mul (pow_nonneg hr.1.le _)]
  calc
    _ = (ENNReal.ofReal (Real.cos r) * ENNReal.ofReal (Real.cos r)⁻¹) *
        (ENNReal.ofReal (Real.sin r ^ m) * (c * a)) := by ac_rfl
    _ = _ := by rw [hcos_inv, one_mul, hpow]; ac_rfl

/-- The graph height after the sine substitution is the exponential chart height. -/
theorem sqrt_one_sub_norm_sincRadial_sq (z : E) (hz : ‖z‖ < Real.pi / 2) :
    Real.sqrt (1 - ‖sincRadial z‖ ^ 2) = Real.cos ‖z‖ := by
  have hn : ‖sincRadial z‖ = |Real.sin ‖z‖| := calc
    ‖sincRadial z‖ = |Real.sinc ‖z‖| * |‖z‖| := by
      simp only [sincRadial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
    _ = |Real.sin ‖z‖| := by rw [← abs_mul, sinc_mul_self]
  rw [hn, sq_abs, sqrt_one_sub_sin_sq (norm_nonneg z) hz]

section RadialMeasure

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- The tangent-plane sine substitution, including the zero-dimensional case. -/
theorem map_sincRadial (c : ℝ≥0∞) :
    (((volume : Measure E).restrict (ball 0 (Real.pi / 2))).withDensity
      (fun z => c * ENNReal.ofReal (Real.sinc ‖z‖ ^ (Module.finrank ℝ E - 1)))).map sincRadial =
    ((volume : Measure E).restrict (ball 0 1)).withDensity
      (fun z => c * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm := continuous_sincRadial (E := E) |>.measurable
  have he : Measurable (fun z : E =>
      c * ENNReal.ofReal (Real.sinc ‖z‖ ^ (Module.finrank ℝ E - 1))) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((Real.continuous_sinc.comp continuous_norm).measurable.pow_const _))
  have hg : Measurable (fun z : E => c * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) := by
    fun_prop
  have hfr : Measurable (fun z : E => f (sincRadial z)) := hf.comp hm
  rw [lintegral_map hf hm, lintegral_withDensity_eq_lintegral_mul _ he hfr,
    lintegral_withDensity_eq_lintegral_mul _ hg hf]
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hball (R : ℝ) (hR : 0 < R) : ball (0 : E) R = univ := by
      ext z
      simp [Subsingleton.elim z (0 : E), hR]
    rw [hball _ (by positivity), hball _ zero_lt_one]
    refine lintegral_congr fun z => ?_
    simp [Subsingleton.elim z (0 : E), sincRadial, Pi.mul_apply]
  · symm
    rw [lintegral_polar_ball 1 (hg.mul hf),
      lintegral_polar_ball _ (he.mul hfr)]
    refine lintegral_congr fun u => ?_
    have hd : ∀ r ∈ Ioo 0 (Real.pi / 2),
        HasDerivWithinAt Real.sin (Real.cos r) (Ioo 0 (Real.pi / 2)) r :=
      fun r _ => (Real.hasDerivAt_sin r).hasDerivWithinAt
    have hsub : Ioo 0 (Real.pi / 2) ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      fun _ hr => ⟨by linarith [hr.1, Real.pi_pos], hr.2.le⟩
    have hmono := (Real.strictMonoOn_sin.mono hsub).monotoneOn
    rw [← sin_image,
      lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo hd hmono]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hsin : 0 < Real.sin r :=
      Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2, Real.pi_pos])
    have hnorm_sin : ‖Real.sin r • (u : E)‖ = Real.sin r := by
      simp [norm_smul, Real.norm_of_nonneg hsin.le]
    have hnorm_r : ‖r • (u : E)‖ = r := by
      simp [norm_smul, Real.norm_of_nonneg hr.1.le]
    simpa only [Pi.mul_apply, hnorm_sin, hnorm_r, sqrt_one_sub_sin_sq hr.1.le hr.2,
      sincRadial_smul_sphere u hr.1.le] using
      radial_weight_identity (Module.finrank ℝ E - 1) c (f (Real.sin r • (u : E))) hr

end RadialMeasure

end

end SigmaModel.Bg.SphereRadial


