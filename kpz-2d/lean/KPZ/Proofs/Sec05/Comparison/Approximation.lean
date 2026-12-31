module

import KPZ.Proofs.Sec05.Trial.Signed
public import KPZ.Proofs.Sec05.Comparison.ApproxTest
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Deterministic bound for the comparison supremum

Average the localized product tests over their centers and control the
error by the absolute multiplier mass and the weighted spatial tail.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ.Comparison

private theorem lintegral_bump_oscillation {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r R : ℝ} (hr : 0 < r) (hrl : 2 * r < l.toReal) (hR : 0 ≤ R) {k : ℕ}
    {f : (Fin k → Plane) → ℝ} (hf : f ∈ starTests l k) (X : Fin k → Plane)
    (hX : X ∈ torusBox l k R) :
    let ρ := centerMeasure l k (R + r)
    let e := k * (1 + k * (R + r)) * r
    (∫⁻ Y, ENNReal.ofReal (bumpProduct l r Y X * |f Y - f X|) ∂ρ) ≤
      ENNReal.ofReal (e * productBumpMass k r) := by
  intro ρ e
  have hm : Measurable (fun Y => ENNReal.ofReal (bumpProduct l r Y X)) :=
    ((bumpProduct_joint_measurable hl hr k).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have he : 0 ≤ e := by dsimp [e]; positivity
  calc
    _ ≤ ∫⁻ Y, ENNReal.ofReal e * ENNReal.ofReal (bumpProduct l r Y X) ∂ρ := by
      apply lintegral_mono
      intro Y
      dsimp only
      rw [← ENNReal.ofReal_mul he, mul_comm e]
      apply ENNReal.ofReal_le_ofReal
      by_cases h : bumpProduct l r Y X = 0
      · rw [h, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (bumpProduct_oscillation hr hR hf h hX)
        (bumpProduct_range hr hrl _ _).1
    _ = _ := by
      rw [lintegral_const_mul _ hm, (bumpProduct_mass hl hlt hr hrl X).2 hX,
        ← ENNReal.ofReal_mul he]

private theorem averaged_test_error {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r R : ℝ} (hr : 0 < r) (hrl : 2 * r < l.toReal) (hR : 0 ≤ R) {k : ℕ}
    {f : (Fin k → Plane) → ℝ} (hf : f ∈ starTests l k) (X : Fin k → Plane) :
    let ρ := centerMeasure l k (R + r)
    let b := productBumpMass k r
    let e := k * (1 + k * (R + r)) * r
    |b * f X - ∫ Y, bumpProduct l r Y X * f Y ∂ρ| ≤
      b * e + (torusBox l k R)ᶜ.indicator (fun _ => 2 * b) X := by
  intro ρ b e
  let _ : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (centerMeasure l k (R+r)))
  have hB (Y : Fin k → Plane) := bumpProduct_range hr hrl Y X
  have hb : 0 < b := productBumpMass_pos k hr
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hm : Measurable (fun Y => bumpProduct l r Y X) :=
    (bumpProduct_joint_measurable hl hr k).comp (measurable_id.prodMk measurable_const)
  have hi := Trial.integrable_bounded (μ := ρ) hm (fun Y => by
    rw [abs_of_nonneg (hB Y).1]
    exact (hB Y).2)
  have hi' : Integrable (fun Y => bumpProduct l r Y X * f Y) ρ := by
    refine Trial.integrable_bounded (B := 1) (hm.mul hf.1.continuous.measurable) (fun Y => ?_)
    rw [abs_mul, abs_of_nonneg (hB Y).1]
    exact (mul_le_of_le_one_right (hB Y).1 (star_abs_le hf Y)).trans (hB Y).2
  have hm' := (bumpProduct_mass (R := R) hl hlt hr hrl X)
  change (∫⁻ Y, ENNReal.ofReal (bumpProduct l r Y X) ∂ρ) ≤ ENNReal.ofReal b ∧
    (X ∈ torusBox l k R → (∫⁻ Y, ENNReal.ofReal (bumpProduct l r Y X) ∂ρ) = ENNReal.ofReal b)
    at hm'
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun Y => (hB Y).1)] at hm'
  by_cases hX : X ∈ torusBox l k R
  · have hb' := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun Y => (hB Y).1) hb.le).mp (hm'.2 hX)
    rw [indicator_of_notMem (show X ∉ (torusBox l k R)ᶜ from not_not_intro hX), add_zero, ← hb',
      ← integral_mul_const, ← integral_sub (hi.mul_const _) hi']
    rw [hb']
    have hdiff : (fun Y => bumpProduct l r Y X * f X - bumpProduct l r Y X * f Y) =
        fun Y => bumpProduct l r Y X * (f X - f Y) := by funext Y; ring
    rw [hdiff]
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb.le he)).mp
    rw [← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hosc := lintegral_bump_oscillation hl hlt hr hrl hR hf X hX
    rw [mul_comm b e]
    refine (lintegral_mono fun Y => ?_).trans hosc
    rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_sub_comm, abs_of_nonneg (hB Y).1]
  · have hb' := (ENNReal.ofReal_le_ofReal_iff hb.le).mp hm'.1
    have hc : |∫ Y, bumpProduct l r Y X * f Y ∂ρ| ≤ ∫ Y, bumpProduct l r Y X ∂ρ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      apply integral_mono hi'.norm hi
      intro Y
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB Y).1]
      exact mul_le_of_le_one_right (hB Y).1 (star_abs_le hf Y)
    rw [indicator_of_mem (show X ∈ (torusBox l k R)ᶜ from hX)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hb.le]
    have hf' := mul_le_of_le_one_right hb.le (star_abs_le hf X)
    linarith only [hf', hc, hb', mul_nonneg hb.le he]

/-- The comparison defect is bounded by an average of signed local tests
and the two deterministic approximation errors. -/
public theorem defect_le_local_average {η : Mollifier} {d v D : ℝ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {r R : ℝ} (hr : 0 < r) (hrl : 2 * r < l.toReal)
    (hR : 0 ≤ R) (n : ℕ) {A : Measure Plane} [IsProbabilityMeasure A]
    (hW : Measurable (weight η d v D l)) {M : ℝ} (hM : ∀ z, |weight η d v D l z| ≤ M) :
    let k := n + 2
    let ρ := centerMeasure l k (R + r)
    let e := k * (1 + k * (R + r)) * r
    let b := ENNReal.ofReal (productBumpMass k r)
    let W := weight η d v D l
    b * comparisonDefect η d v l D n A ≤
      (∫⁻ Y, ENNReal.ofReal |∫ X, multiplierChange η d v l D (bumpProduct l r Y) X
        ∂Measure.pi fun _ => A| ∂ρ) +
      b * (ENNReal.ofReal e * absoluteMass W A + 2 * spatialTail l n R W A) := by
  intro k ρ e b W
  let _ : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (centerMeasure l k (R+r)))
  let ν : Measure (Fin k → Plane) := Measure.pi fun _ => A
  let w (X : Fin k → Plane) := W (X 0 - X 1)
  have hπ (i : Fin k) : Measurable (fun X : Fin k → Plane => X i) := measurable_pi_apply i
  have hm : Measurable w := hW.comp ((hπ 0).sub (hπ 1))
  have hb := productBumpMass_pos k hr
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hBM (Y X : Fin k → Plane) := bumpProduct_range hr hrl Y X
  change _ ≤ (∫⁻ Y, ENNReal.ofReal |∫ X, bumpProduct l r Y X * w X ∂ν| ∂ρ) + _
  unfold comparisonDefect
  rw [ENNReal.mul_iSup]
  refine iSup_le fun f => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hf => ?_
  let F (p : (Fin k → Plane) × (Fin k → Plane)) := bumpProduct l r p.1 p.2 * (f p.1 * w p.2)
  have hF : Measurable F := (bumpProduct_joint_measurable hl hr k).mul
    ((hf.1.continuous.measurable.comp measurable_fst).mul (hm.comp measurable_snd))
  have hFi : Integrable F (ρ.prod ν) := by
    refine Trial.integrable_bounded (B := M) hF (fun p => ?_)
    dsimp only [F]
    rw [abs_mul, abs_mul, abs_of_nonneg (hBM ..).1]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hBM ..).2).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (star_abs_le hf _)).trans (hM _))
  let G (X : Fin k → Plane) := ∫ Y, bumpProduct l r Y X * f Y ∂ρ
  let E (X : Fin k → Plane) := (productBumpMass k r * f X - G X) * w X
  have hGc : (fun X => ∫ Y, F (Y, X) ∂ρ) = fun X => G X * w X := by
    funext X
    change (∫ Y, F (Y, X) ∂ρ) = (∫ Y, bumpProduct l r Y X * f Y ∂ρ) * w X
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun Y => (mul_assoc _ _ _).symm
  have hF' : (fun Y => ∫ X, F (Y, X) ∂ν) =
      fun Y => f Y * ∫ X, bumpProduct l r Y X * w X ∂ν := by
    funext Y
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun X => mul_left_comm _ _ _
  have hGi : Integrable (fun X => G X * w X) ν := hGc ▸ hFi.integral_prod_right
  have hfi : Integrable (fun X => f X * w X) ν :=
    Trial.integrable_bounded (B := M) (hf.1.continuous.measurable.mul hm) (fun X => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (star_abs_le hf X)).trans (hM _))
  have hcomp (X : Fin k → Plane) : productBumpMass k r * (f X * w X) = E X + G X * w X := by
    dsimp [E]
    ring
  have hEi : Integrable E ν := by
    convert (hfi.const_mul (productBumpMass k r)).sub hGi using 1
    funext X
    dsimp [E]
    ring
  change b * ‖∫ X, f X * w X ∂ν‖ₑ ≤ _
  have hleft : b * ‖∫ X, f X * w X ∂ν‖ₑ =
      ‖(∫ X, E X ∂ν) + ∫ Y, f Y * (∫ X, bumpProduct l r Y X * w X ∂ν) ∂ρ‖ₑ := by
    change ENNReal.ofReal (productBumpMass k r) * _ = _
    rw [← Real.enorm_eq_ofReal hb.le, ← enorm_mul, ← integral_const_mul]
    have hsplit : (∫ X, productBumpMass k r * (f X * w X) ∂ν) =
        ∫ X, E X + G X * w X ∂ν := integral_congr_ae (ae_of_all _ hcomp)
    rw [hsplit, integral_add hEi hGi, ← hGc, ← integral_integral_swap (f := fun Y X => F (Y, X)) hFi, hF']
  rw [hleft]
  refine (enorm_add_le _ _).trans ((add_le_add (enorm_integral_le_lintegral_enorm _)
    (enorm_integral_le_lintegral_enorm _)).trans ?_)
  rw [add_comm]
  apply add_le_add
  · exact lintegral_mono fun Y => by
      rw [enorm_mul]
      simp only [Real.enorm_eq_ofReal_abs]
      rw [mul_comm]
      have hY : ENNReal.ofReal |f Y| ≤ 1 :=
        (ENNReal.ofReal_le_ofReal (star_abs_le hf Y)).trans_eq ENNReal.ofReal_one
      exact mul_le_of_le_one_right bot_le hY
  · have hmW : Measurable (fun X => ENNReal.ofReal |w X|) := hm.norm.ennreal_ofReal
    have hE₀ := (measurableSet_torusBox l k R).compl
    rw [← lintegral_firstPair n hW A]
    change _ ≤ b * (ENNReal.ofReal e * (∫⁻ X, ENNReal.ofReal |w X| ∂ν) +
      2 * (∫⁻ X in (torusBox l k R)ᶜ, ENNReal.ofReal |w X| ∂ν))
    rw [← lintegral_indicator hE₀, ← lintegral_const_mul _ hmW,
      ← lintegral_const_mul _ (hmW.indicator hE₀)]
    have hm₁ : Measurable (fun X => ENNReal.ofReal e * ENNReal.ofReal |w X|) :=
      measurable_const.mul hmW
    have hm₂ : Measurable (fun X => 2 * (torusBox l k R)ᶜ.indicator
        (fun X => ENNReal.ofReal |w X|) X) := measurable_const.mul (hmW.indicator hE₀)
    rw [← lintegral_add_left hm₁ _]
    have hm₃ : Measurable (fun X => ENNReal.ofReal e * ENNReal.ofReal |w X| +
        2 * (torusBox l k R)ᶜ.indicator (fun X => ENNReal.ofReal |w X|) X) := hm₁.add hm₂
    rw [← lintegral_const_mul _ hm₃]
    apply lintegral_mono
    intro X
    have h := averaged_test_error hl hlt hr hrl hR hf X
    change |productBumpMass k r * f X - G X| ≤ productBumpMass k r * e +
      (torusBox l k R)ᶜ.indicator (fun _ => 2 * productBumpMass k r) X at h
    change ‖(productBumpMass k r * f X - G X) * w X‖ₑ ≤
      b * (ENNReal.ofReal e * ENNReal.ofReal |w X| +
        2 * (torusBox l k R)ᶜ.indicator (fun X => ENNReal.ofReal |w X|) X)
    rw [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    by_cases hX : X ∈ torusBox l k R
    · have hnot : X ∉ (torusBox l k R)ᶜ := not_not_intro hX
      rw [indicator_of_notMem hnot, mul_zero, add_zero, ← mul_assoc, ← ENNReal.ofReal_mul hb.le]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (by simpa only [indicator_of_notMem hnot, add_zero] using h)) bot_le
    · have hm : X ∈ (torusBox l k R)ᶜ := hX
      rw [indicator_of_mem hm, ← add_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_add he (by norm_num), ← ENNReal.ofReal_mul hb.le]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by
        rw [mul_add, mul_comm (productBumpMass k r) 2]
        simpa only [indicator_of_mem hm] using h)) bot_le

end KPZ.Comparison
