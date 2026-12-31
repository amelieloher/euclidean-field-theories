module

public import SigmaModel.Statements.Bg.Lattice.CellPoincare
import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
import SigmaModel.Proofs.Bg.Lattice.Cell.Jensen
import SigmaModel.Proofs.Bg.Lattice.Cell.SmoothTranslationVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Square-integral Poincaré inequality on a cell

The local cell projection estimates in Paper 1, L7942, L7964 and L8289.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.Bg

private noncomputable def halfSegment (x y : Amb 2) (t : ℝ) : Amb 2 :=
  x + t • ((1 / 2 : ℝ) • (y - x))

private theorem halfSegment_eq (x y : Amb 2) (t : ℝ) :
    halfSegment x y t = (1 - t / 2) • x + (t / 2) • y := by
  ext i
  change x i + t * (1 / 2 * (y i - x i)) = (1 - t / 2) * x i + (t / 2) * y i
  ring

private theorem halfSegment_mem {a x y : Amb 2} {h : ℝ} (hx : x ∈ planeCell a h)
    (hy : y ∈ planeCell a h) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    halfSegment x y t ∈ planeCell a h := by
  rw [halfSegment_eq]
  intro i
  change a i ≤ (1 - t / 2) * x i + (t / 2) * y i ∧
    (1 - t / 2) * x i + (t / 2) * y i < a i + h
  have ht₀ := ht.1
  have ht₁ := ht.2
  have hr : 0 < 1 - t / 2 := by linarith
  have hs : 0 ≤ t / 2 := by positivity
  constructor
  · nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr (hx i).1),
      mul_nonneg hs (sub_nonneg.mpr (hy i).1)]
  · nlinarith only [mul_pos hr (sub_pos.mpr (hx i).2),
      mul_nonneg hs (sub_nonneg.mpr (hy i).2.le)]

private theorem affine_lintegral_le {D : Set (Amb 2)} (hD : MeasurableSet D)
    {G : Amb 2 → ℝ≥0∞} (hG : Measurable G) {r : ℝ} (hr : 1 / 2 ≤ r) (v : Amb 2)
    (hmap : ∀ x ∈ D, r • x + v ∈ D) :
    (∫⁻ x in D, G (r • x + v)) ≤ 4 * ∫⁻ x in D, G x := by
  have hr₀ : 0 < r := by linarith
  have hg : Measurable (D.indicator G) := hG.indicator hD
  have hf : Measurable (fun x : Amb 2 => D.indicator G (x + v)) := by fun_prop
  have hs : Measurable (fun x : Amb 2 => r • x) := by fun_prop
  calc
    _ = ∫⁻ x in D, D.indicator G (r • x + v) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hD (μ := volume)] with x hx
      exact (indicator_of_mem (hmap x hx) G).symm
    _ ≤ ∫⁻ x, D.indicator G (r • x + v) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ x in D, G x := by
      rw [← lintegral_map hf hs, Measure.map_addHaar_smul volume hr₀.ne',
        finrank_euclideanSpace_fin, abs_of_nonneg (by positivity), lintegral_smul_measure,
        smul_eq_mul, lintegral_add_right_eq_self, lintegral_indicator hD]
    _ ≤ _ := by
      have hinv : (r ^ 2)⁻¹ ≤ (4 : ℝ) := by
        rw [← one_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r + 1 / 2 by positivity)]
      gcongr
      exact (ENNReal.ofReal_le_ofReal hinv).trans_eq (by norm_num)

private noncomputable def halfEnergy (G : Amb 2 → ℝ≥0∞) (x y : Amb 2) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) 1, G (halfSegment x y t)

private theorem measurable_halfEnergy {G : Amb 2 → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun p : Amb 2 × Amb 2 => halfEnergy G p.1 p.2) := by
  have hm : Measurable (fun p : (Amb 2 × Amb 2) × ℝ =>
      G (halfSegment p.1.1 p.1.2 p.2)) := by
    unfold halfSegment
    fun_prop
  exact hm.lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))

private theorem lintegral_halfEnergy_le {G : Amb 2 → ℝ≥0∞} (hG : Measurable G)
    {a y : Amb 2} {h : ℝ} (hy : y ∈ planeCell a h) :
    (∫⁻ x in planeCell a h, halfEnergy G x y) ≤ 4 * ∫⁻ x in planeCell a h, G x := by
  have hD := Cell.measurableSet_planeCell a h
  unfold halfEnergy
  rw [lintegral_lintegral_swap]
  · calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, 4 * ∫⁻ x in planeCell a h, G x := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
        have ht₁ := ht.2
        simp_rw [halfSegment_eq]
        exact affine_lintegral_le hD hG (by linarith) _
          (fun x hx => (halfSegment_eq x y t) ▸ halfSegment_mem hx hy ht)
      _ = _ := by simp
  · refine Measurable.aemeasurable ?_
    unfold Function.uncurry halfSegment
    fun_prop

private theorem half_increment (f : Amb 2 → ℝ) (hf : ContDiff ℝ 1 f)
    (x y : Amb 2) :
    ENNReal.ofReal ((f (halfSegment x y 1) - f x) ^ 2) ≤
      ENNReal.ofReal (‖y - x‖ ^ 2 / 4) *
        halfEnergy (fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) x y := by
  let u := (1 / 2 : ℝ) • (y - x)
  let g := fun t : ℝ => fderiv ℝ f (x + t • u) u
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have hm : ν.real univ = 1 := by simp [ν, measureReal_def]
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp)
  have hc := hf.continuous_fderiv one_ne_zero
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hg2 : Integrable (fun t => g t ^ 2) ν := (hg.pow 2).integrableOn_Ioc
  have h₁ := Cell.integral_sq_le (μ := ν) hg.integrableOn_Ioc hg2 (by rw [hm]; norm_num)
  rw [hm, one_mul] at h₁
  have he : f (halfSegment x y 1) - f x = ∫ t, g t ∂ν := by
    simp only [halfSegment, one_smul]
    rw [Cell.integral_deriv_segment f hf, intervalIntegral.integral_of_le zero_le_one]
  rw [he]
  refine (ENNReal.ofReal_le_ofReal h₁).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hg2 (ae_of_all _ fun _ => sq_nonneg _), halfEnergy,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hnorm := (fderiv ℝ f (x + t • u)).le_opNorm u
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hu : ‖u‖ = (1 / 2 : ℝ) * ‖y - x‖ := by
    change ‖(1 / 2 : ℝ) • (y - x)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  change g t ^ 2 ≤ ‖y - x‖ ^ 2 / 4 * ‖fderiv ℝ f (x + t • u)‖ ^ 2
  calc
    _ ≤ (‖fderiv ℝ f (x + t • u)‖ * ‖u‖) ^ 2 := by
      simpa only [g, Real.norm_eq_abs, sq_abs] using hs
    _ = _ := by rw [hu]; ring

private theorem avg_increment (f : Amb 2 → ℝ) (hf : Continuous f) (a x : Amb 2)
    {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal (h ^ 2) *
        ENNReal.ofReal ((f x - (∫ z in planeCell a h, f z) / h ^ 2) ^ 2) ≤
      ∫⁻ y in planeCell a h, ENNReal.ofReal ((f x - f y) ^ 2) := by
  let D := planeCell a h
  let μ := volume.restrict D
  let w := fun y => f x - f y
  have hw : Continuous w := continuous_const.sub hf
  have hi := Cell.integrableOn_planeCell_of_continuous hw a hh.le
  have hi₂ := Cell.integrableOn_planeCell_of_continuous (hw.pow 2) a hh.le
  let : IsFiniteMeasure μ := Cell.finiteMeasure_planeCell a hh.le
  have hm : μ.real univ = h ^ 2 := by
    rw [measureReal_restrict_apply_univ, Cell.volumeReal_planeCell a hh.le]
  have h₁ := Cell.integral_sq_le (μ := μ) hi hi₂ (by rw [hm]; positivity)
  rw [hm] at h₁
  have he : (∫ y in D, w y) = h ^ 2 * (f x - (∫ z in D, f z) / h ^ 2) := by
    rw [integral_sub (integrable_const _) (Cell.integrableOn_planeCell_of_continuous hf a hh.le),
      setIntegral_const, Cell.volumeReal_planeCell a hh.le, smul_eq_mul]
    field_simp
    rfl
  rw [he, mul_pow, pow_two (h ^ 2), mul_assoc] at h₁
  have hv := (mul_le_mul_iff_right₀ (sq_pos_of_pos hh)).mp h₁
  have hconv : ENNReal.ofReal (∫ y, w y ^ 2 ∂μ) =
      ∫⁻ y in D, ENNReal.ofReal ((f x - f y) ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal (show Integrable (fun y => w y ^ 2) μ from hi₂)
      (ae_of_all _ fun _ => sq_nonneg _)
  rw [← ENNReal.ofReal_mul (sq_nonneg h), ← hconv]
  exact ENNReal.ofReal_le_ofReal hv

private theorem pair_increment (f : Amb 2 → ℝ) (hf : ContDiff ℝ 1 f)
    {a x y : Amb 2} {h : ℝ} (hx : x ∈ planeCell a h) (hy : y ∈ planeCell a h) :
    ENNReal.ofReal ((f x - f y) ^ 2) ≤
      ENNReal.ofReal (h ^ 2) *
        (halfEnergy (fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) x y +
         halfEnergy (fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) y x) := by
  let m := halfSegment x y 1
  have hm : halfSegment y x 1 = m := by
    rw [show m = halfSegment x y 1 from rfl, halfSegment_eq, halfSegment_eq]
    norm_num [add_comm]
  have hb₁ := half_increment f hf x y
  have hb₂ := half_increment f hf y x
  rw [hm, norm_sub_rev] at hb₂
  have hdist := Cell.norm_sq_sub_le hy hx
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
          linarith

private theorem lintegral_add_halfEnergy {μ : Measure (Amb 2)} [SFinite μ]
    {G : Amb 2 → ℝ≥0∞} (hG : Measurable G) {A : ℝ≥0∞} (hA : A ≠ ⊤) :
    (∫⁻ x, ∫⁻ y, A * (halfEnergy G x y + halfEnergy G y x) ∂μ ∂μ) =
      A * ((∫⁻ x, ∫⁻ y, halfEnergy G x y ∂μ ∂μ) +
        ∫⁻ x, ∫⁻ y, halfEnergy G y x ∂μ ∂μ) := by
  have hm := measurable_halfEnergy hG
  have hone (x : Amb 2) :
      (∫⁻ y, A * (halfEnergy G x y + halfEnergy G y x) ∂μ) =
        A * ((∫⁻ y, halfEnergy G x y ∂μ) + ∫⁻ y, halfEnergy G y x ∂μ) := by
    have hmₓ : Measurable (fun y => halfEnergy G x y) :=
      hm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul' A _ hA, lintegral_add_left hmₓ]
  have hm₁ : Measurable (fun x => ∫⁻ y, halfEnergy G x y ∂μ) :=
    hm.lintegral_prod_right' (ν := μ)
  calc
    _ = ∫⁻ x, A * ((∫⁻ y, halfEnergy G x y ∂μ) + ∫⁻ y, halfEnergy G y x ∂μ) ∂μ :=
      lintegral_congr hone
    _ = _ := by rw [lintegral_const_mul' A _ hA, lintegral_add_left hm₁]

private theorem lintegral_pairEnergy_le {a : Amb 2} {h : ℝ} (hh : 0 ≤ h)
    {G : Amb 2 → ℝ≥0∞} (hG : Measurable G) :
    let μ := volume.restrict (planeCell a h)
    let A := ENNReal.ofReal (h ^ 2)
    (∫⁻ x, ∫⁻ y, A * (halfEnergy G x y + halfEnergy G y x) ∂μ ∂μ) ≤
      A * (8 * A * ∫⁻ z, G z ∂μ) := by
  dsimp only
  let μ := volume.restrict (planeCell a h)
  let A := ENNReal.ofReal (h ^ 2)
  let E := ∫⁻ z, G z ∂μ
  change (∫⁻ x, ∫⁻ y, A * (halfEnergy G x y + halfEnergy G y x) ∂μ ∂μ) ≤ A * (8 * A * E)
  have ha : μ univ = A := by simp [μ, Cell.volume_planeCell a hh, A]
  have hib :
      (∫⁻ x, ∫⁻ y, halfEnergy G y x ∂μ ∂μ) ≤ 4 * A * E := by
    calc
      _ ≤ ∫⁻ _x, 4 * E ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (Cell.measurableSet_planeCell a h) (μ := volume)]
          with x hx
        exact lintegral_halfEnergy_le hG hx
      _ = _ := by rw [lintegral_const, ha]; ac_rfl
  have hia :
      (∫⁻ x, ∫⁻ y, halfEnergy G x y ∂μ ∂μ) ≤ 4 * A * E := by
    rw [lintegral_lintegral_swap (measurable_halfEnergy hG).aemeasurable]
    exact hib
  rw [lintegral_add_halfEnergy hG ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ A
  calc
    _ ≤ 4 * A * E + 4 * A * E := add_le_add hia hib
    _ = _ := by rw [← add_mul, ← add_mul]; norm_num

private theorem lintegral_avg_le (f : Amb 2 → ℝ) (hf : ContDiff ℝ 1 f) (a : Amb 2)
    {h : ℝ} (hh : 0 < h) :
    let D := planeCell a h
    let μ := volume.restrict D
    let avg := (∫ x in D, f x) / h ^ 2
    (∫⁻ x, ENNReal.ofReal ((f x - avg) ^ 2) ∂μ) ≤
      8 * ENNReal.ofReal (h ^ 2) * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2) ∂μ := by
  dsimp only
  let D := planeCell a h
  let μ := volume.restrict D
  let A := ENNReal.ofReal (h ^ 2)
  let G := fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)
  let avg := (∫ x in D, f x) / h ^ 2
  change (∫⁻ x, ENNReal.ofReal ((f x - avg) ^ 2) ∂μ) ≤ 8 * A * ∫⁻ x, G x ∂μ
  have hD := Cell.measurableSet_planeCell a h
  have hc := hf.continuous_fderiv one_ne_zero
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hA : A ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hh)).ne'
  have hfin : A ≠ ⊤ := ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_right hA hfin).mp
  rw [← lintegral_const_mul' A _ hfin]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) ∂μ ∂μ :=
      lintegral_mono fun x => avg_increment f hf.continuous a x hh
    _ ≤ ∫⁻ x, ∫⁻ y, A * (halfEnergy G x y + halfEnergy G y x) ∂μ ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hD (μ := volume)] with x hx
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hD (μ := volume)] with y hy
      exact pair_increment f hf hx hy
    _ ≤ _ := lintegral_pairEnergy_le hh.le hG

theorem CellPoincareL2.proof : CellPoincareL2.Stmt := by
  refine ⟨8, by norm_num, ?_⟩
  intro f hf a h hh
  let D := planeCell a h
  let μ := volume.restrict D
  let avg := (∫ x in D, f x) / h ^ 2
  change (∫ x in D, |f x - avg| ^ 2) ≤ 8 * h ^ 2 * ∫ x in D, ‖fderiv ℝ f x‖ ^ 2
  have hc := hf.continuous_fderiv one_ne_zero
  have hi₁ : Integrable (fun x => (f x - avg) ^ 2) μ :=
    Cell.integrableOn_planeCell_of_continuous ((hf.continuous.sub continuous_const).pow 2) a hh.le
  have hi₂ : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ :=
    Cell.integrableOn_planeCell_of_continuous (hc.norm.pow 2) a hh.le
  have hout : (∫⁻ x, ENNReal.ofReal ((f x - avg) ^ 2) ∂μ) ≤
      8 * ENNReal.ofReal (h ^ 2) * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2) ∂μ :=
    lintegral_avg_le f hf a hh
  rw [← ofReal_integral_eq_lintegral_ofReal hi₁ (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hi₂ (ae_of_all _ fun _ => sq_nonneg _),
    show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ← ENNReal.ofReal_mul (by positivity)] at hout
  simpa only [sq_abs] using (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))).mp hout

end SigmaModel.Bg
