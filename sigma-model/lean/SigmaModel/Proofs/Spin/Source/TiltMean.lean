module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Normalized Gaussian-tilt mean expansion
L3483–L3487. The normalized density has a quadratic remainder in the
size of the potential. The mean remainder uses only the first absolute
moment of the test. The density calculation adapts the normalized-density
bound in `SigmaModel/Proofs/Spin/Tilt/Covariance.lean` of this repository.
-/

public section

namespace SigmaModel.SpinSource

open MeasureTheory

private theorem exp_remainder {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (W : X → ℝ) (hW : Measurable W) {a : ℝ} (ha' : a ≤ 1)
    (hbound : ∀ z, |W z| ≤ a) :
    let D := fun z => Real.exp (-W z)
    let Z := ∫ z, D z ∂μ
    let r := fun z => D z - 1 + W z
    Integrable D μ ∧ Integrable W μ ∧ Integrable r μ ∧
      1 / 3 ≤ Z ∧ |Z - 1| ≤ 2 * a ∧ ∀ z, |r z| ≤ a ^ 2 := by
  intro D Z r
  have hd : ∀ z, ‖D z‖ ≤ 3 := by
    intro z
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound z)).1])).trans
      Real.exp_one_lt_three.le
  have hDi : Integrable D μ := Integrable.of_bound
    hW.neg.exp.aestronglyMeasurable 3 (ae_of_all μ hd)
  have hWi : Integrable W μ := Integrable.of_bound hW.aestronglyMeasurable a
    (ae_of_all μ (fun z => by simpa only [Real.norm_eq_abs] using hbound z))
  have hri : Integrable r μ := (hDi.sub (integrable_const 1)).add hWi
  refine ⟨hDi, hWi, hri, ?_, ?_, ?_⟩
  · have hlow : Real.exp (-1) ≤ Z := by
      simpa using integral_mono (integrable_const (Real.exp (-1))) hDi
        (fun z => Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound z)).2]))
    refine le_trans ?_ hlow
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le
  · have h : ‖∫ z, D z - 1 ∂μ‖ ≤ 2 * a := by
      have H : ∀ᵐ z ∂μ, ‖D z - 1‖ ≤ 2 * a := by
        refine ae_of_all μ (fun z => ?_)
        rw [Real.norm_eq_abs]
        exact (Real.abs_exp_sub_one_le (by simpa using (hbound z).trans ha')).trans
          (by rw [abs_neg]; exact mul_le_mul_of_nonneg_left (hbound z) (by norm_num))
      simpa using norm_integral_le_of_norm_le_const H
    simpa only [integral_sub hDi (integrable_const (1 : ℝ)), integral_const,
      probReal_univ, one_smul, Real.norm_eq_abs, Z] using h
  · intro z
    have h := Real.abs_exp_sub_one_sub_id_le
      (show |-W z| ≤ 1 by simpa using (hbound z).trans ha')
    rw [← sq_abs, abs_neg] at h
    simpa only [r, D, sub_neg_eq_add] using h.trans (pow_le_pow_left₀ (abs_nonneg _) (hbound z) 2)

/-- First-order expansion of a normalized exponential density, including its normalization. -/
theorem normalized_density_remainder {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (W : X → ℝ) (hW : Measurable W) {a : ℝ} (ha' : a ≤ 1)
    (hbound : ∀ z, |W z| ≤ a) :
    ∀ z, |Real.exp (-W z) / (∫ y, Real.exp (-W y) ∂μ) - 1 +
      (W z - ∫ y, W y ∂μ)| ≤ 18 * a ^ 2 := by
  let D := fun z => Real.exp (-W z)
  let Z := ∫ z, D z ∂μ
  let r := fun z => D z - 1 + W z
  obtain ⟨hDi, hWi, hri, hZ, hZ₁, hr⟩ := exp_remainder μ W hW ha' hbound
  change 1 / 3 ≤ Z at hZ
  have hZpos : 0 < Z := by linarith
  have hrmean : (∫ z, r z ∂μ) = Z - 1 + ∫ z, W z ∂μ := by
    dsimp only [r]
    have hsub : Integrable (fun z => D z - 1) μ := hDi.sub (integrable_const 1)
    rw [integral_add hsub hWi, integral_sub hDi (integrable_const 1), integral_const]
    simp [Z, D]
  have hWmean : |∫ y, W y ∂μ| ≤ a := by
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (f := W) (C := a)
      (ae_of_all μ fun z => by simpa only [Real.norm_eq_abs] using hbound z)
  have hrmean' : |∫ y, r y ∂μ| ≤ a ^ 2 := by
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (f := r) (C := a ^ 2)
      (ae_of_all μ fun z => by simpa only [Real.norm_eq_abs] using hr z)
  intro z
  let w := W z - ∫ y, W y ∂μ
  have hw : |w| ≤ 2 * a := (abs_sub _ _).trans (by linarith [hbound z])
  have hp : |w * (Z - 1)| ≤ 4 * a ^ 2 := by
    rw [abs_mul, show 4 * a ^ 2 = (2 * a) * (2 * a) by ring]
    exact mul_le_mul hw hZ₁ (abs_nonneg _) (by linarith [abs_nonneg (W z), hbound z])
  change |D z / Z - 1 + w| ≤ _
  have he : D z / Z - 1 + w =
      (r z - (∫ y, r y ∂μ) + w * (Z - 1)) / Z := by
    rw [hrmean]
    dsimp only [w, r]
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
  refine (abs_add_le _ _).trans ?_
  have hd := (abs_sub (r z) (∫ y, r y ∂μ)).trans (add_le_add (hr z) hrmean')
  nlinarith only [hd, hp, mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hZ)]

private theorem integrable_bounded_smul {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X}
    {f : X → E} (hf : Integrable f μ) {w : X → ℝ} (hw : Measurable w)
    {M : ℝ} (hb : ∀ z, |w z| ≤ M) :
    Integrable (fun z => w z • f z) μ := by
  refine (hf.norm.const_mul M).mono' (hw.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  exact ae_of_all μ fun z => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

/-- The normalized first-order tilt formula with an integrable vector-valued observable.
The bound uses its absolute first moment, so constants may first be subtracted. -/
theorem tilted_mean_remainder {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (W : X → ℝ) (hW : Measurable W) {a : ℝ} (ha' : a ≤ 1)
    (hbound : ∀ z, |W z| ≤ a) (f : X → E) (hf : Integrable f μ) :
    ‖(∫ z, f z ∂μ.tilted (fun z => -W z)) - (∫ z, f z ∂μ) +
      (∫ z, (W z - ∫ y, W y ∂μ) • f z ∂μ)‖ ≤
        18 * a ^ 2 * ∫ z, ‖f z‖ ∂μ := by
  let ρ := fun z => Real.exp (-W z) / ∫ y, Real.exp (-W y) ∂μ
  let w := fun z => W z - ∫ y, W y ∂μ
  let r := fun z => ρ z - 1 + w z
  have hρ : Measurable ρ := hW.neg.exp.div measurable_const
  have hw : Measurable w := hW.sub measurable_const
  have hr : Measurable r := (hρ.sub measurable_const).add hw
  have hrbound : ∀ z, |r z| ≤ 18 * a ^ 2 :=
    normalized_density_remainder μ W hW ha' hbound
  have hwbound : ∀ z, |w z| ≤ a + |∫ y, W y ∂μ| := fun z =>
    (abs_sub _ _).trans (add_le_add (hbound z) le_rfl)
  have hρbound (z : X) : |ρ z| ≤ 18 * a ^ 2 + 1 + (a + |∫ y, W y ∂μ|) := by
    have he : ρ z = r z + 1 - w z := by dsimp only [r]; ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (by rw [abs_one]; exact add_le_add (hrbound z) le_rfl))
      (hwbound z))
  have hρf := integrable_bounded_smul hf hρ hρbound
  have hwf := integrable_bounded_smul hf hw hwbound
  rw [integral_tilted]
  change ‖(∫ z, ρ z • f z ∂μ) - (∫ z, f z ∂μ) + (∫ z, w z • f z ∂μ)‖ ≤ _
  have he : (fun z => r z • f z) =
      fun z => (ρ z • f z - f z) + w z • f z := by
    funext z
    simp [r, add_smul, sub_smul]
  have hsub : Integrable (fun z => ρ z • f z - f z) μ := hρf.sub hf
  rw [← integral_sub hρf hf, ← integral_add hsub hwf, ← he]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono
  · exact (integrable_bounded_smul hf hr hrbound).norm
  · exact hf.norm.const_mul _
  · intro z
    change ‖r z • f z‖ ≤ 18 * a ^ 2 * ‖f z‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hrbound z) (norm_nonneg _)

/-- The first-order correction can use an approximation to the observable. -/
theorem tilted_mean_approximant {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (W : X → ℝ) (hW : Measurable W) {a : ℝ} (ha' : a ≤ 1)
    (hbound : ∀ z, |W z| ≤ a) (f u : X → E) (hf : Integrable f μ) (hu : Integrable u μ) :
    ‖(∫ z, f z ∂μ.tilted (fun z => -W z)) - (∫ z, f z ∂μ) +
      (∫ z, (W z - ∫ y, W y ∂μ) • u z ∂μ)‖ ≤
        18 * a ^ 2 * (∫ z, ‖f z‖ ∂μ) + 2 * a * (∫ z, ‖u z - f z‖ ∂μ) := by
  let w := fun z => W z - ∫ y, W y ∂μ
  have hw : Measurable w := hW.sub measurable_const
  have hm : |∫ y, W y ∂μ| ≤ a := by
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (f := W) (C := a)
      (ae_of_all μ fun z => by simpa only [Real.norm_eq_abs] using hbound z)
  have hb : ∀ z, |w z| ≤ 2 * a := fun z =>
    (abs_sub _ _).trans (by linarith [hbound z])
  have hfu : Integrable (fun z => u z - f z) μ := hu.sub hf
  have hdiff : ‖∫ z, w z • (u z - f z) ∂μ‖ ≤ 2 * a * ∫ z, ‖u z - f z‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    apply integral_mono (integrable_bounded_smul hfu hw hb).norm (hfu.norm.const_mul _)
    intro z
    change ‖w z • (u z - f z)‖ ≤ 2 * a * ‖u z - f z‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)
  have he : (∫ z, w z • (u z - f z) ∂μ) =
      (∫ z, w z • u z ∂μ) - (∫ z, w z • f z ∂μ) := by
    simp_rw [smul_sub]
    exact integral_sub (integrable_bounded_smul hu hw hb) (integrable_bounded_smul hf hw hb)
  let R := (∫ z, f z ∂μ.tilted (fun z => -W z)) - ∫ z, f z ∂μ
  change ‖R + ∫ z, w z • u z ∂μ‖ ≤ _
  rw [show R + ∫ z, w z • u z ∂μ =
      (R + ∫ z, w z • f z ∂μ) + ∫ z, w z • (u z - f z) ∂μ from by rw [he]; abel]
  exact (norm_add_le _ _).trans (add_le_add (tilted_mean_remainder μ W hW ha' hbound f hf) hdiff)

end SigmaModel.SpinSource
