module

public import Phi44.Proofs.S8b.Subgauss.Moments
public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Minkowski's inequality for the conditional moments in paper lines 2500–2502. -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Subgauss

/-- A pointwise bound on a conditional norm gives a bound in the marginal law. -/
public theorem norm_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} {κ : Y → Measure X} (hκ : Measurable κ)
    {F : X → ℝ} (hF : Measurable F) {A : Y → ℝ} {s : ℝ} (hs : 0 < s)
    (h : ∀ y, eLpNorm' F s (κ y) ≤ ‖A y‖ₑ) :
    eLpNorm' F s (ν.bind κ) ≤ eLpNorm' A s ν := by
  unfold eLpNorm'
  rw [Measure.lintegral_bind hκ.aemeasurable (hF.enorm.pow_const _).aemeasurable]
  apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hs.le)
  exact lintegral_mono fun y =>
    (ENNReal.rpow_inv_le_iff hs).mp (by simpa only [eLpNorm', one_div] using h y)

/-- Add back the conditional mean after bounding the centered fluctuation. -/
public theorem norm_uncenter {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F : X → ℝ} (hF : Measurable F) {s m D A : ℝ}
    (hs : 1 ≤ s) (hD : 0 ≤ D) (hm : |m| ≤ A)
    (h : eLpNorm' (fun x => F x - m) s μ ≤ ENNReal.ofReal D) :
    eLpNorm' F s μ ≤ ‖D + A‖ₑ := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have he : F = (fun x => F x - m) + (fun _ => m) := by
    funext x
    exact (sub_add_cancel _ _).symm
  have hnorm := eLpNorm'_add_le (μ := μ) (q := s)
    (f := fun x => F x - m) (g := fun _ => m)
    (hF.sub measurable_const).aestronglyMeasurable aestronglyMeasurable_const hs
  rw [eLpNorm'_const_of_isProbabilityMeasure m hs₀] at hnorm
  calc
    _ ≤ eLpNorm' (fun x => F x - m) s μ + ‖m‖ₑ := by
      nth_rw 1 [he]
      exact hnorm
    _ ≤ ENNReal.ofReal D + ‖m‖ₑ := add_le_add h le_rfl
    _ ≤ ‖D + A‖ₑ := by
      simp only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hD ((abs_nonneg _).trans hm))]
      rw [← ENNReal.ofReal_add hD (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl hm)

/-- The coarse norm of the weighted conditional-mean bound controls the next level. -/
public theorem norm_weighted {Y I : Type*} [MeasurableSpace Y] [Fintype I] {ν : Measure Y}
    [IsProbabilityMeasure ν] {F : I → Y → ℝ} (hF : ∀ i, Measurable (F i))
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {s D B : ℝ}
    (hs : 1 ≤ s) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (h : ∀ i, eLpNorm' (F i) s ν ≤ ENNReal.ofReal B) :
    eLpNorm' (fun y => D + ∑ i, w i * |F i y|) s ν ≤ ENNReal.ofReal (D + (∑ i, w i) * B) := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let G (i : I) (y : Y) := w i * |F i y|
  have hG (i : I) : Measurable (G i) := (continuous_abs.measurable.comp (hF i)).const_mul _
  have hsum : eLpNorm' (∑ i, G i) s ν ≤ ENNReal.ofReal ((∑ i, w i) * B) := by
    refine (eLpNorm'_sum_le (fun i _ => (hG i).aestronglyMeasurable) hs).trans ?_
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) hB)]
    apply Finset.sum_le_sum
    intro i _
    change eLpNorm' (w i • fun y => |F i y|) s ν ≤ _
    have hmul := eLpNorm'_const_smul_le (c := w i) (f := fun y => |F i y|) (μ := ν) hs₀
    rw [← ofReal_norm, Real.norm_of_nonneg (hw i), show (fun y => |F i y|) = fun y => ‖F i y‖ from
      funext fun _ => (Real.norm_eq_abs _).symm, eLpNorm'_norm] at hmul
    rw [ENNReal.ofReal_mul (hw i)]
    exact hmul.trans (mul_le_mul_of_nonneg_left (h i) zero_le)
  have he : (fun y => D + ∑ i, w i * |F i y|) = (fun _ => D) + ∑ i, G i := by
    ext y
    simp only [Pi.add_apply, Finset.sum_apply, G]
  rw [he]
  have hmeas : Measurable (∑ i, G i) := by
    rw [show (∑ i, G i) = (fun y => ∑ i, G i y) from funext fun _ => Finset.sum_apply _ _ _]
    exact Finset.measurable_sum Finset.univ fun i _ => hG i
  refine (eLpNorm'_add_le (μ := ν) (f := fun _ => D) aestronglyMeasurable_const
    hmeas.aestronglyMeasurable hs).trans ?_
  rw [eLpNorm'_const_of_isProbabilityMeasure D hs₀, ← ofReal_norm, Real.norm_of_nonneg hD,
    ENNReal.ofReal_add hD (mul_nonneg (Finset.sum_nonneg fun i _ => hw i) hB)]
  exact add_le_add le_rfl hsum

end Phi44.Proofs.Subgauss
