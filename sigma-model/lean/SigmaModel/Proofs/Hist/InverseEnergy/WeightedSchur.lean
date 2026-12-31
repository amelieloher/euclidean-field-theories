module

public import SigmaModel.Proofs.Hist.InverseEnergy.BoundedTests

/-! # Weighted Schur inequality for HistoryInverseEnergy (P2:L2095–2103) -/

public section

open MeasureTheory

namespace SigmaModel.HistoryInverseEnergy

section

variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsFiniteMeasure ν]
  {K : A → A → ℝ} {t w a s : A → ℝ}

omit [IsFiniteMeasure ν] in
private theorem schur_row (hw₀ : ∀ i, 0 < w i)
    (hrow : ∀ i, (∫ j, K i j * w j ∂ν) ≤ w i * s i / 2) (i : A) (c : ℝ) (hc : 0 ≤ c) :
    (∫ j, K i j * c * (w j / w i) ∂ν) ≤ c * s i / 2 := by
  have he (j : A) : K i j * c * (w j / w i) = c / w i * (K i j * w j) := by ring
  simp_rw [he, integral_const_mul]
  calc
    c / w i * (∫ j, K i j * w j ∂ν) ≤ c / w i * (w i * s i / 2) :=
      mul_le_mul_of_nonneg_left (hrow i) (div_nonneg hc (hw₀ i).le)
    _ = c * s i / 2 := by field_simp [ne_of_gt (hw₀ i)]

/-- Two row bounds for a symmetric nonnegative kernel control its weighted quadratic form.
The second row weight is the product of the first row weight and the form weight. -/
theorem weighted_schur (hK : BoundedMeasurable (Function.uncurry K))
    (hs : ∀ i j, K i j = K j i) (hK₀ : ∀ i j, 0 ≤ K i j)
    (ht : BoundedMeasurable t) (ht₀ : ∀ i, 0 ≤ t i)
    (hw : BoundedMeasurable w) (hwInv : BoundedMeasurable (fun i => (w i)⁻¹))
    (hw₀ : ∀ i, 0 < w i) (ha : BoundedMeasurable a) (hs' : BoundedMeasurable s)
    (hrow : ∀ i, (∫ j, K i j * w j ∂ν) ≤ w i * s i / 2)
    (hcol : ∀ i, (∫ j, K i j * (t j * w j) ∂ν) ≤ t i * w i * s i / 2) :
    (∫ i, ∫ j, t i * K i j * (a i * a j) ∂ν ∂ν) ≤
      (∫ i, t i * a i ^ 2 * s i ∂ν) / 2 := by
  let A₁ (i j : A) := K i j * (t i * a i ^ 2) * (w j / w i)
  let A₂ (i j : A) := K i j * (t i * a j ^ 2) * (w i / w j)
  have h₁ : BoundedMeasurable (Function.uncurry A₁) := by
    simp only [A₁, div_eq_mul_inv]
    exact
      (hK.mul ((ht.mul ha.sq).comp measurable_fst)).mul
        ((hw.comp measurable_snd).mul (hwInv.comp measurable_fst))
  have h₂ : BoundedMeasurable (Function.uncurry A₂) := by
    simp only [A₂, div_eq_mul_inv]
    exact
      (hK.mul ((ht.comp measurable_fst).mul (ha.sq.comp measurable_snd))).mul
        ((hw.comp measurable_fst).mul (hwInv.comp measurable_snd))
  have h₀ : BoundedMeasurable (fun z : A × A => t z.1 * K z.1 z.2 * (a z.1 * a z.2)) :=
    ((ht.comp measurable_fst).mul hK).mul ((ha.comp measurable_fst).mul (ha.comp measurable_snd))
  have hpoint (i j : A) : 2 * (t i * K i j * (a i * a j)) ≤ A₁ i j + A₂ i j := by
    have hp := sq_nonneg (a i * w j - a j * w i)
    have hh : 2 * (a i * a j) ≤ a i ^ 2 * (w j / w i) + a j ^ 2 * (w i / w j) := by
      have he : a i ^ 2 * (w j / w i) + a j ^ 2 * (w i / w j) =
          ((a i * w j) ^ 2 + (a j * w i) ^ 2) / (w i * w j) := by
        field_simp [ne_of_gt (hw₀ i), ne_of_gt (hw₀ j)]
      rw [he, le_div_iff₀ (mul_pos (hw₀ i) (hw₀ j))]
      nlinarith only [hp]
    have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg (ht₀ i) (hK₀ i j))
    dsimp [A₁, A₂]
    calc
      _ = t i * K i j * (2 * (a i * a j)) := by ring
      _ ≤ _ := hh'
      _ = _ := by ring
  have hhalf : Integrable (fun i => t i * a i ^ 2 * s i / 2) ν := by
    simpa only [div_eq_mul_inv] using
      (((ht.mul ha.sq).mul hs').mul (BoundedMeasurable.const (2 : ℝ)⁻¹)).integrable ν
  have hI₁ : (∫ i, ∫ j, A₁ i j ∂ν ∂ν) ≤ (∫ i, t i * a i ^ 2 * s i ∂ν) / 2 := by
    rw [← integral_div]
    apply integral_mono ((h₁.integral_right ν).integrable ν) hhalf
    intro i
    exact schur_row hw₀ hrow i (t i * a i ^ 2) (mul_nonneg (ht₀ i) (sq_nonneg _))
  have hI₂ : (∫ i, ∫ j, A₂ i j ∂ν ∂ν) ≤ (∫ i, t i * a i ^ 2 * s i ∂ν) / 2 := by
    rw [integral_integral_swap (h₂.integrable _), ← integral_div]
    have hb : BoundedMeasurable (fun z : A × A => A₂ z.2 z.1) :=
      h₂.comp (measurable_snd.prodMk measurable_fst)
    apply integral_mono ((hb.integral_right ν).integrable ν) hhalf
    intro i
    have he (j : A) : A₂ j i = (a i ^ 2 / w i) * (K i j * (t j * w j)) := by
      dsimp [A₂]
      rw [hs j i]
      ring
    simp_rw [he, integral_const_mul]
    calc
      _ ≤ (a i ^ 2 / w i) * (t i * w i * s i / 2) :=
        mul_le_mul_of_nonneg_left (hcol i) (div_nonneg (sq_nonneg _) (hw₀ i).le)
      _ = _ := by field_simp [ne_of_gt (hw₀ i)]
  have hsum : 2 * (∫ i, ∫ j, t i * K i j * (a i * a j) ∂ν ∂ν) ≤
      (∫ i, ∫ j, A₁ i j ∂ν ∂ν) + ∫ i, ∫ j, A₂ i j ∂ν ∂ν := by
    have hadd := integral_integral_add (h₁.integrable (ν.prod ν)) (h₂.integrable (ν.prod ν))
    simp only [Function.uncurry] at hadd
    rw [← hadd, ← integral_const_mul]
    simp_rw [← integral_const_mul]
    have hl := (BoundedMeasurable.const (A := A × A) (2 : ℝ)).mul h₀
    have hr : BoundedMeasurable (fun z : A × A => A₁ z.1 z.2 + A₂ z.1 z.2) := by
      have hn : BoundedMeasurable (fun z : A × A => -A₂ z.1 z.2) :=
        ⟨h₂.measurable.neg, by simpa only [norm_neg, Function.uncurry] using h₂.bound⟩
      simpa only [sub_neg_eq_add, Function.uncurry] using h₁.sub hn
    apply integral_mono ((hl.integral_right ν).integrable ν) ((hr.integral_right ν).integrable ν)
    intro i
    exact integral_mono ((hl.comp (measurable_const.prodMk measurable_id)).integrable ν)
      ((hr.comp (measurable_const.prodMk measurable_id)).integrable ν) (hpoint i)
  linarith

end

end SigmaModel.HistoryInverseEnergy





