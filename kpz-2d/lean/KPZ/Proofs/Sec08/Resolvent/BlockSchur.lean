module

public import Mathlib.MeasureTheory.Measure.Prod
import KPZ.Proofs.Sec08.Resolvent.Schur
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Schur bounds with weights on the pair supports

The weights in Step 2 are the pair factors times positive functions on the
particle configurations.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

private theorem resolvent_schur_from_row {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (R : X → ℝ≥0∞) (a : ℝ≥0∞) {b w : X → ℝ≥0∞}
    (hb : Measurable b) (hw : Measurable w) (hR : Measurable R)
    {C u : ℝ≥0∞} (h : (∫⁻ y, R y * (b y ^ (2 : ℕ) * w y) ∂μ) ≤ C * u) :
    (∫⁻ y, (a * R y * b y) * (if b y = 0 then 1 else b y * w y) ∂μ) ≤
      C * (if a = 0 then 1 else a * u) := by
  by_cases ha : a = 0
  · simp [ha]
  simp only [ite_eq_right ha]
  have he (y : X) :
      a * R y * b y * (if b y = 0 then 1 else b y * w y) =
        a * (R y * (b y ^ (2 : ℕ) * w y)) := by
    by_cases hby : b y = 0
    · simp [hby]
    · simp only [ite_eq_right hby, pow_two]
      ac_rfl
  simp_rw [he]
  have hm : Measurable (fun y => R y * (b y ^ (2 : ℕ) * w y)) :=
    hR.mul ((hb.pow_const _).mul hw)
  rw [lintegral_const_mul _ hm]
  exact (mul_le_mul' le_rfl h).trans_eq (by ac_rfl)

public theorem resolvent_block_schur {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {R : X × X → ℝ≥0∞} (hR : Measurable R)
    (hSymm : ∀ x y, R (x, y) = R (y, x))
    {a b : X → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    (hat : ∀ x, a x ≠ ⊤) (hbt : ∀ x, b x ≠ ⊤)
    {w w' : X → ℝ} (hw : Measurable w) (hw' : Measurable w')
    (hw₀ : ∀ x, 0 < w x) (hw'₀ : ∀ x, 0 < w' x)
    {g h : X → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h)
    {C : ℝ≥0∞}
    (hr : ∀ x, (∫⁻ y, R (x, y) * (b y ^ (2 : ℕ) * ENNReal.ofReal (w' y)) ∂μ) ≤
        C * ENNReal.ofReal (w x))
    (hc : ∀ y, (∫⁻ x, R (y, x) * (a x ^ (2 : ℕ) * ENNReal.ofReal (w x)) ∂μ) ≤
        C * ENNReal.ofReal (w' y)) :
    (∫⁻ x, ∫⁻ y, g x * (a x * R (x, y) * b y) * h y ∂μ ∂μ) ≤
      C * (∫⁻ x, g x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ y, h y ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  let p := fun x => if a x = 0 then 1 else a x * ENNReal.ofReal (w x)
  let q := fun y => if b y = 0 then 1 else b y * ENNReal.ofReal (w' y)
  have hp : Measurable p :=
    measurable_const.piecewise (measurableSet_eq_fun ha measurable_const) (ha.mul hw.ennreal_ofReal)
  have hq : Measurable q :=
    measurable_const.piecewise (measurableSet_eq_fun hb measurable_const) (hb.mul hw'.ennreal_ofReal)
  have hp₀ (x : X) : p x ≠ 0 := by
    by_cases he : a x = 0
    · simp [p, he]
    · simp only [p, ite_eq_right he, ne_eq, mul_eq_zero, not_or]
      exact ⟨he, (ENNReal.ofReal_pos.mpr (hw₀ x)).ne'⟩
  have hq₀ (y : X) : q y ≠ 0 := by
    by_cases he : b y = 0
    · simp [q, he]
    · simp only [q, ite_eq_right he, ne_eq, mul_eq_zero, not_or]
      exact ⟨he, (ENNReal.ofReal_pos.mpr (hw'₀ y)).ne'⟩
  have hp₁ (x : X) : p x ≠ ⊤ := by
    by_cases he : a x = 0
    · simp [p, he]
    · rw [show p x = a x * ENNReal.ofReal (w x) from ite_eq_right he]
      exact ENNReal.mul_ne_top (hat x) ENNReal.ofReal_ne_top
  have hq₁ (y : X) : q y ≠ ⊤ := by
    by_cases he : b y = 0
    · simp [q, he]
    · rw [show q y = b y * ENNReal.ofReal (w' y) from ite_eq_right he]
      exact ENNReal.mul_ne_top (hbt y) ENNReal.ofReal_ne_top
  let K : X × X → ℝ≥0∞ := fun z => a z.1 * R z * b z.2
  have hK : Measurable K :=
    ((ha.comp measurable_fst).mul hR).mul (hb.comp measurable_snd)
  have hmeas (x : X) : Measurable (fun y => R (x, y)) :=
    hR.comp (measurable_const.prodMk measurable_id)
  have hr' (x : X) : (∫⁻ y, K (x, y) * q y ∂μ) ≤ C * p x :=
    resolvent_schur_from_row (fun y => R (x, y)) (a x)
      hb hw'.ennreal_ofReal (hmeas x) (hr x)
  have hc' (y : X) : (∫⁻ x, K (x, y) * p x ∂μ) ≤ C * q y := by
    have he (x : X) : K (x, y) = b y * R (y, x) * a x := by
      change a x * R (x, y) * b y = _
      rw [hSymm x y]
      ac_rfl
    simp_rw [he]
    exact resolvent_schur_from_row (fun x => R (y, x)) (b y)
      ha hw.ennreal_ofReal (hmeas y) (hc y)
  have hCC : (C * C) ^ (1 / 2 : ℝ) = C := by
    rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hschur := resolventSchur_form hK hp hq hg hh hp₀ hp₁ hq₀ hq₁
    (ae_of_all _ hr') (ae_of_all _ hc')
  rw [hCC] at hschur
  exact hschur

end KPZ
