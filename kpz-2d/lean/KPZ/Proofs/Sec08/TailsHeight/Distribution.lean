module

public import Mathlib.Probability.Distributions.Exponential
import KPZ.Proofs.Foundations.Convexity.PrekopaMarginal
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Distribution functions under exponential smoothing

Prékopa's theorem applied to the convolution in Step 4 of the proof of Lemma 8.2.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TailsHeight

private theorem weighted_log_le {x y z : ℝ≥0∞}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxt : x ≠ ⊤) (hyt : y ≠ ⊤) (hzt : z ≠ ⊤) {a b : ℝ}
    (h : x ^ a * y ^ b ≤ z) :
    a * Real.log x.toReal + b * Real.log y.toReal ≤ Real.log z.toReal := by
  have hx' := ENNReal.toReal_pos hx hxt
  have hy' := ENNReal.toReal_pos hy hyt
  have hz' := ENNReal.toReal_pos hz hzt
  have hreal := ENNReal.toReal_mono hzt h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hreal
  have hlog := Real.strictMonoOn_log.monotoneOn
    (show 0 < x.toReal ^ a * y.toReal ^ b by positivity) hz' hreal
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx', Real.log_rpow hy'] at hlog
  simpa only [mul_comm] using hlog

private theorem exp_weighted_le {x y z : ℝ} {a b : ℝ}
    (h : a * x + b * y ≤ z) :
    ENNReal.ofReal (Real.exp x) ^ a * ENNReal.ofReal (Real.exp y) ^ b ≤
      ENNReal.ofReal (Real.exp z) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by simpa only [mul_comm] using h))

private theorem prekopa_real (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (h : ∀ z₀ z₁ u₀ u₁ t : ℝ, 0 ≤ t → t ≤ 1 →
      f z₀ u₀ ^ (1 - t) * f z₁ u₁ ^ t ≤
        f ((1 - t) * z₀ + t * z₁) ((1 - t) * u₀ + t * u₁))
    (z₀ z₁ t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∫⁻ u, f z₀ u) ^ (1 - t) * (∫⁻ u, f z₁ u) ^ t ≤
      ∫⁻ u, f ((1 - t) * z₀ + t * z₁) u := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  let g := fun z (u : Fin 1 → ℝ) => f z (e u)
  have hg : Measurable (Function.uncurry g) :=
    hf.comp (measurable_fst.prodMk (e.measurable.comp measurable_snd))
  have hg' := Foundations.prekopaMarginal 1 g hg (fun z₀ z₁ u₀ u₁ t h₀ h₁ =>
    h z₀ z₁ (e u₀) (e u₁) t h₀ h₁) z₀ z₁ t ht₀ ht₁
  have he := volume_preserving_piUnique (fun _ : Fin 1 => ℝ)
  have heq (z : ℝ) : ∫⁻ u, g z u = ∫⁻ u, f z u :=
    he.lintegral_comp_emb e.measurableEmbedding _
  simpa only [heq] using hg'

private theorem expMeasure_one :
    expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl

/-- The probability of an exponential exceeding a threshold, including nonpositive thresholds. -/
public theorem expMeasure_one_tail (x : ℝ) :
    expMeasure 1 (Ici x) = ENNReal.ofReal (min 1 (Real.exp (-x))) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let : NullSingletonClass (expMeasure 1) := by
    rw [expMeasure_one]
    infer_instance
  have he : expMeasure 1 (Ici x) = expMeasure 1 (Ioi x) :=
    measure_congr Ioi_ae_eq_Ici.symm
  rw [he, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  change (expMeasure 1).real (Ioi x) = _
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq one_pos, one_mul]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, min_eq_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))]
    ring
  · rw [ite_eq_right hx, sub_zero, min_eq_left (Real.one_le_exp_iff.mpr (neg_nonneg.mpr (le_of_not_ge hx)))]

/-- Conditioning on the first coordinate gives the survival formula in Step 3 of the proof of Lemma
8.2. -/
public theorem exp_smoothed_survival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {F : Ω → ℝ} (hF : Measurable F) (z : ℝ) :
    (P.prod (expMeasure 1)) {p | z ≤ F p.1 + p.2} =
      ∫⁻ ω, ENNReal.ofReal (min 1 (Real.exp (F ω - z))) ∂P := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hs : MeasurableSet {p : Ω × ℝ | z ≤ F p.1 + p.2} :=
    measurableSet_le measurable_const ((hF.comp measurable_fst).add measurable_snd)
  rw [Measure.prod_apply hs]
  apply lintegral_congr
  intro ω
  have he : Prod.mk ω ⁻¹' {p | z ≤ F p.1 + p.2} = Ici (z - F ω) := by
    ext u
    exact (sub_le_iff_le_add').symm
  rw [he, expMeasure_one_tail, neg_sub]

private theorem smooth_cdf_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F) (z : ℝ) :
    (P.prod (expMeasure 1)) {p | F p.1 + p.2 ≤ z} =
      ∫⁻ u, exponentialPDF 1 u * P {ω | F ω ≤ z - u} := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hs : MeasurableSet {p : Ω × ℝ | F p.1 + p.2 ≤ z} :=
    measurableSet_le ((hF.comp measurable_fst).add measurable_snd) measurable_const
  rw [Measure.prod_apply_symm hs, expMeasure_one, lintegral_withDensity_eq_lintegral_mul]
  · apply lintegral_congr
    intro u
    have he : (fun x : Ω => (x, u)) ⁻¹' {p | F p.1 + p.2 ≤ z} = {ω | F ω ≤ z - u} := by
      ext ω
      exact le_sub_iff_add_le.symm
    rw [Pi.mul_apply, he]
  · exact (measurable_exponentialPDFReal 1).ennreal_ofReal
  · exact measurable_measure_prodMk_right hs

/-- The log CDF remains concave after adding an independent mean-one exponential. -/
public theorem concaveOn_log_smooth_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F)
    (hpos : ∀ z, P {ω | F ω ≤ z} ≠ 0)
    (hconc : ConcaveOn ℝ univ fun z => Real.log (P {ω | F ω ≤ z}).toReal) :
    ConcaveOn ℝ univ fun z => Real.log ((P.prod (expMeasure 1)) {p | F p.1 + p.2 ≤ z}).toReal := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let G := fun z : ℝ => P {ω | F ω ≤ z}
  let H := fun z : ℝ => (P.prod (expMeasure 1)) {p | F p.1 + p.2 ≤ z}
  let f := fun z u : ℝ => exponentialPDF 1 u * G (z - u)
  have hGtop (z : ℝ) : G z ≠ ⊤ := measure_ne_top _ _
  have hGmono : Monotone G := fun _ _ hab => measure_mono fun _ hw => hw.trans hab
  have hf : Measurable (Function.uncurry f) :=
    ((measurable_exponentialPDFReal 1).ennreal_ofReal.comp measurable_snd).mul
      (hGmono.measurable.comp (measurable_fst.sub measurable_snd))
  have hfpos (z u : ℝ) (hu : 0 ≤ u) : f z u ≠ 0 := by
    change exponentialPDF 1 u * G (z - u) ≠ 0
    rw [exponentialPDF_of_nonneg hu, one_mul, one_mul]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' (hpos _)
  have hHpos (z : ℝ) : H z ≠ 0 := by
    change (P.prod (expMeasure 1)) _ ≠ 0
    rw [smooth_cdf_eq P hF]
    intro hz
    have hzero := (lintegral_eq_zero_iff (hf.comp (measurable_const.prodMk measurable_id))).1 hz
    have hnull : volume (Ici (0 : ℝ)) = 0 := by
      apply measure_mono_null (t := {u | f z u ≠ 0}) (fun u hu => hfpos z u hu)
      exact ae_iff.mp hzero
    simp [Real.volume_Ici] at hnull
  have hstep (z₀ z₁ u₀ u₁ t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
      f z₀ u₀ ^ (1 - t) * f z₁ u₁ ^ t ≤
        f ((1 - t) * z₀ + t * z₁) ((1 - t) * u₀ + t * u₁) := by
    rcases ht₀.eq_or_lt with rfl | ht₀
    · simp
    rcases ht₁.eq_or_lt with rfl | ht₁
    · simp
    have ha : 0 < 1 - t := sub_pos.mpr ht₁
    by_cases h₀ : 0 ≤ u₀
    · by_cases h₁ : 0 ≤ u₁
      · have hm : 0 ≤ (1 - t) * u₀ + t * u₁ := by positivity
        have hfx (z u : ℝ) (hu : 0 ≤ u) :
            f z u = ENNReal.ofReal (Real.exp (-u + Real.log (G (z - u)).toReal)) := by
          simp only [f, exponentialPDF_of_nonneg hu, one_mul, Real.exp_add]
          rw [Real.exp_log (ENNReal.toReal_pos (hpos _) (hGtop _)),
            ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (hGtop _)]
        rw [hfx _ _ h₀, hfx _ _ h₁, hfx _ _ hm]
        apply exp_weighted_le
        have hc := hconc.2 (mem_univ (z₀ - u₀)) (mem_univ (z₁ - u₁))
          ha.le ht₀.le (sub_add_cancel 1 t)
        simp only [smul_eq_mul] at hc
        have he : (1 - t) * z₀ + t * z₁ - ((1 - t) * u₀ + t * u₁) =
            (1 - t) * (z₀ - u₀) + t * (z₁ - u₁) := by ring
        rw [he]
        linarith only [hc]
      · simp [f, exponentialPDF_of_neg (lt_of_not_ge h₁), ENNReal.zero_rpow_of_pos ht₀]
    · simp [f, exponentialPDF_of_neg (lt_of_not_ge h₀), ENNReal.zero_rpow_of_pos ha]
  refine ⟨convex_univ, fun z₀ _ z₁ _ a b ha hb hab => ?_⟩
  have he : 1 - b = a := by linarith only [hab]
  have h := prekopa_real f hf hstep z₀ z₁ b hb (by linarith only [hab, ha])
  rw [he, ← smooth_cdf_eq P hF z₀, ← smooth_cdf_eq P hF z₁,
    ← smooth_cdf_eq P hF (a * z₀ + b * z₁)] at h
  exact weighted_log_le (hHpos z₀) (hHpos z₁) (hHpos _) (measure_ne_top _ _)
    (measure_ne_top _ _) (measure_ne_top _ _) h

end KPZ.TailsHeight
