module

public import SigmaModel.Proofs.Bg.Lattice.Cell.Jensen
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Midpoint estimates on convex domains

P2:L3933–3937. The midpoint argument generalizes the Paper 1
cell proof in `SigmaModel/Proofs/Bg/Lattice/Cell/PoincareL2.lean`.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace SigmaModel.BallPoincare

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Affine images of a restricted Haar integral, with a lower bound on dilation. -/
theorem affine_lintegral_le {D : Set E} (hD : MeasurableSet D)
    {G : E → ℝ≥0∞} (hG : Measurable G) {a : ℝ} (ha : 1 / 2 ≤ a) (v : E)
    (hmap : ∀ x ∈ D, a • x + v ∈ D) :
    (∫⁻ x in D, G (a • x + v)) ≤
      (2 : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ x in D, G x := by
  have ha₀ : 0 < a := by linarith
  have hg : Measurable (D.indicator G) := hG.indicator hD
  have hf : Measurable (fun x : E => D.indicator G (x + v)) := by fun_prop
  have hs : Measurable (fun x : E => a • x) := by fun_prop
  calc
    _ = ∫⁻ x in D, D.indicator G (a • x + v) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hD (μ := volume)] with x hx
      exact (indicator_of_mem (hmap x hx) G).symm
    _ ≤ ∫⁻ x, D.indicator G (a • x + v) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ((a ^ Module.finrank ℝ E)⁻¹) * ∫⁻ x in D, G x := by
      rw [← lintegral_map hf hs, Measure.map_addHaar_smul volume ha₀.ne',
        abs_of_nonneg (by positivity), lintegral_smul_measure,
        smul_eq_mul, lintegral_add_right_eq_self, lintegral_indicator hD]
    _ ≤ _ := by
      gcongr
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      rw [← inv_pow]
      gcongr
      exact (inv_le_comm₀ ha₀ (by norm_num)).2 (by simpa using ha)

private def halfSegment (x y : E) (t : ℝ) : E :=
  x + t • ((1 / 2 : ℝ) • (y - x))

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
private theorem halfSegment_eq (x y : E) (t : ℝ) :
    halfSegment x y t = (1 - t / 2) • x + (t / 2) • y := by
  unfold halfSegment
  module

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
private theorem halfSegment_mem {D : Set E} (hD : Convex ℝ D) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    halfSegment x y t ∈ D := by
  rw [halfSegment_eq]
  exact hD hx hy (by linarith [ht.2]) (by linarith [ht.1]) (by ring)

private def halfEnergy (G : E → ℝ≥0∞) (x y : E) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) 1, G (halfSegment x y t)

omit [Measure.IsAddHaarMeasure (volume : Measure E)] in
private theorem measurable_halfEnergy {G : E → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun p : E × E => halfEnergy G p.1 p.2) := by
  have hm : Measurable (fun p : (E × E) × ℝ =>
      G (halfSegment p.1.1 p.1.2 p.2)) := by
    unfold halfSegment
    fun_prop
  exact hm.lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))

private theorem lintegral_halfEnergy_le {D : Set E} (hD : MeasurableSet D)
    (hc : Convex ℝ D) {G : E → ℝ≥0∞} (hG : Measurable G) {y : E} (hy : y ∈ D) :
    (∫⁻ x in D, halfEnergy G x y) ≤
      (2 : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ x in D, G x := by
  unfold halfEnergy
  rw [lintegral_lintegral_swap]
  · calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1,
          (2 : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ x in D, G x := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
        simp_rw [halfSegment_eq]
        exact affine_lintegral_le hD hG (by linarith [ht.2]) _
          (fun x hx => (halfSegment_eq x y t) ▸
            halfSegment_mem hc hx hy ⟨ht.1.le, ht.2⟩)
      _ = _ := by simp
  · refine Measurable.aemeasurable ?_
    unfold Function.uncurry halfSegment
    fun_prop

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
private theorem half_increment {D : Set E} (hc : Convex ℝ D)
    (f : E → ℝ) (hf : ∀ x ∈ D, ContDiffAt ℝ 1 f x)
    {G : E → ℝ≥0∞} (hG : ∀ z ∈ D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤ G z)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ENNReal.ofReal ((f (halfSegment x y 1) - f x) ^ 2) ≤
      ENNReal.ofReal (‖y - x‖ ^ 2 / 4) * halfEnergy G x y := by
  let u := (1 / 2 : ℝ) • (y - x)
  let g := fun t : ℝ => fderiv ℝ f (x + t • u) u
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have hm : ν.real univ = 1 := by simp [ν, measureReal_def]
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp)
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • u ∈ D :=
    halfSegment_mem hc hx hy ht
  have hg : ContinuousOn g (Icc 0 1) := by
    intro t ht
    have h := (hf _ (hmem t ht)).continuousAt_fderiv one_ne_zero
    have hc : Continuous (fun t : ℝ => x + t • u) := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => fderiv ℝ f (x + t • u)) t :=
      ContinuousAt.comp (f := fun t : ℝ => x + t • u) h hc.continuousAt
    exact (hd.clm_apply continuousAt_const).continuousWithinAt
  have hg1 : Integrable g ν := (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hg2 : Integrable (fun t => g t ^ 2) ν :=
    ((hg.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h₁ := Bg.Cell.integral_sq_le hg1 hg2 (by rw [hm]; norm_num)
  rw [hm, one_mul] at h₁
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => f (x + t • u)) (g t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h1 := ((hf _ (hmem t ht)).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => x + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x
    exact h1.comp_hasDerivAt t h2
  have he : f (halfSegment x y 1) - f x = ∫ t, g t ∂ν := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hg.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    simpa [halfSegment, u, ν] using h.symm
  rw [he]
  refine (ENNReal.ofReal_le_ofReal h₁).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hg2 (ae_of_all _ fun _ => sq_nonneg _), halfEnergy,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
  have hnorm := (fderiv ℝ f (x + t • u)).le_opNorm u
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hu : ‖u‖ = (1 / 2 : ℝ) * ‖y - x‖ := by
    simp [u, norm_smul]
  calc
    ENNReal.ofReal (g t ^ 2) ≤ ENNReal.ofReal ((‖fderiv ℝ f (x + t • u)‖ * ‖u‖) ^ 2) :=
      ENNReal.ofReal_le_ofReal (by simpa only [g, Real.norm_eq_abs, sq_abs] using hs)
    _ = ENNReal.ofReal (‖y - x‖ ^ 2 / 4) *
        ENNReal.ofReal (‖fderiv ℝ f (halfSegment x y t)‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity), hu]
      congr 1
      change _ = ‖y - x‖ ^ 2 / 4 * ‖fderiv ℝ f (x + t • u)‖ ^ 2
      ring
    _ ≤ _ := mul_le_mul_right (hG _ (hmem t ⟨ht.1.le, ht.2⟩)) _

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
private theorem pair_increment {D : Set E} (hc : Convex ℝ D)
    (f : E → ℝ) (hf : ∀ x ∈ D, ContDiffAt ℝ 1 f x)
    {G : E → ℝ≥0∞} (hG : ∀ z ∈ D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤ G z)
    {R : ℝ} (_hR : 0 ≤ R) {x y : E} (hx : x ∈ D) (hy : y ∈ D)
    (hxy : ‖y - x‖ ≤ 2 * R) :
    ENNReal.ofReal ((f x - f y) ^ 2) ≤
      ENNReal.ofReal (2 * R ^ 2) * (halfEnergy G x y + halfEnergy G y x) := by
  let m := halfSegment x y 1
  have hm : halfSegment y x 1 = m := by
    rw [show m = halfSegment x y 1 from rfl, halfSegment_eq, halfSegment_eq]
    norm_num [add_comm]
  have hb₁ := half_increment hc f hf hG hx hy
  have hb₂ := half_increment hc f hf hG hy hx
  rw [hm, norm_sub_rev] at hb₂
  calc
    _ ≤ ENNReal.ofReal (2 * ((f m - f x) ^ 2 + (f m - f y) ^ 2)) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (2 * f m - f x - f y)])
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      calc
        _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (‖y - x‖ ^ 2 / 4) * _ +
            ENNReal.ofReal (‖y - x‖ ^ 2 / 4) * _) :=
          mul_le_mul_right (add_le_add hb₁ hb₂) _
        _ ≤ _ := by
          rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          gcongr
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) hxy 2]

/-- Integrated squared differences on a bounded convex domain, controlled by any
measurable majorant of the squared local derivative. -/
theorem convex_pair_lintegral_le {D : Set E} (hD : MeasurableSet D) (hc : Convex ℝ D)
    (hfin : volume D ≠ ∞) (f : E → ℝ) (hf : ∀ x ∈ D, ContDiffAt ℝ 1 f x)
    {G : E → ℝ≥0∞} (hG : Measurable G)
    (hgrad : ∀ z ∈ D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤ G z)
    {R : ℝ} (hR : 0 ≤ R) (hdiam : ∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ 2 * R) :
    (∫⁻ x in D, ∫⁻ y in D, ENNReal.ofReal ((f x - f y) ^ 2)) ≤
      ENNReal.ofReal (4 * R ^ 2) * (2 : ℝ≥0∞) ^ Module.finrank ℝ E *
        volume D * ∫⁻ z in D, G z := by
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  let A := ENNReal.ofReal (2 * R ^ 2)
  let B := (2 : ℝ≥0∞) ^ Module.finrank ℝ E
  let J := ∫⁻ z, G z ∂μ
  have hm := measurable_halfEnergy hG
  have hib : (∫⁻ x, ∫⁻ y, halfEnergy G y x ∂μ ∂μ) ≤ B * volume D * J := by
    calc
      _ ≤ ∫⁻ _x, B * J ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hD (μ := volume)] with x hx
        exact lintegral_halfEnergy_le hD hc hG hx
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]; ac_rfl
  have hia : (∫⁻ x, ∫⁻ y, halfEnergy G x y ∂μ ∂μ) ≤ B * volume D * J := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    exact hib
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, A * (halfEnergy G x y + halfEnergy G y x) ∂μ ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hD (μ := volume)] with x hx
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hD (μ := volume)] with y hy
      exact pair_increment hc f hf hgrad hR hx hy (hdiam x hx y hy)
    _ = A * ((∫⁻ x, ∫⁻ y, halfEnergy G x y ∂μ ∂μ) +
        ∫⁻ x, ∫⁻ y, halfEnergy G y x ∂μ ∂μ) := by
      have hone (x : E) :
          (∫⁻ y, A * (halfEnergy G x y + halfEnergy G y x) ∂μ) =
            A * ((∫⁻ y, halfEnergy G x y ∂μ) + ∫⁻ y, halfEnergy G y x ∂μ) := by
        have hmₓ : Measurable (fun y => halfEnergy G x y) :=
          hm.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmₓ]
      have hm₁ : Measurable (fun x => ∫⁻ y, halfEnergy G x y ∂μ) :=
        hm.lintegral_prod_right' (ν := μ)
      simp_rw [hone]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm₁]
    _ ≤ A * (B * volume D * J + B * volume D * J) :=
      mul_le_mul_right (add_le_add hia hib) _
    _ = _ := by
      rw [← two_mul, ← mul_assoc]
      have hA : A * 2 = ENNReal.ofReal (4 * R ^ 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      rw [hA]
      simp only [B, J, μ]
      ac_rfl

/-- Pair estimate with normalized Haar probability on a convex bounded set. -/
theorem normalized_convex_pair_le {D : Set E} (hD : MeasurableSet D) (hc : Convex ℝ D)
    (hpos : volume D ≠ 0) (hfin : volume D ≠ ∞)
    (f : E → ℝ) (hf : ∀ x ∈ D, ContDiffAt ℝ 1 f x)
    {G : E → ℝ≥0∞} (hG : Measurable G)
    (hgrad : ∀ z ∈ D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤ G z)
    {R : ℝ} (hR : 0 ≤ R) (hdiam : ∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ 2 * R) :
    let ν := normalize ((volume : Measure E).restrict D)
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) ∂ν ∂ν) ≤
      ENNReal.ofReal (4 * R ^ 2) * 2 ^ Module.finrank ℝ E * ∫⁻ z, G z ∂ν := by
  dsimp only
  simp only [normalize, Measure.restrict_apply_univ, lintegral_smul_measure, smul_eq_mul]
  have h := convex_pair_lintegral_le hD hc hfin f hf hG hgrad hR hdiam
  calc
    _ ≤ (volume D)⁻¹ * ((volume D)⁻¹ *
        (ENNReal.ofReal (4 * R ^ 2) * 2 ^ Module.finrank ℝ E * volume D *
          ∫⁻ z in D, G z)) := by
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hpos)]
      gcongr
    _ = _ := by
      rw [show (volume D)⁻¹ * ((volume D)⁻¹ *
          (ENNReal.ofReal (4 * R ^ 2) * 2 ^ Module.finrank ℝ E * volume D *
            ∫⁻ z in D, G z)) =
          ((volume D)⁻¹ * volume D) *
            (ENNReal.ofReal (4 * R ^ 2) * 2 ^ Module.finrank ℝ E *
              ((volume D)⁻¹ * ∫⁻ z in D, G z)) by ac_rfl,
        ENNReal.inv_mul_cancel hpos hfin, one_mul]

end

end SigmaModel.BallPoincare
