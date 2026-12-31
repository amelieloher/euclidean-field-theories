module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Nonnegative row norms

The sum of the (L^1) and (L^2) seminorms and its integral triangle inequality,
used in Step 4 of the proof of Lemma 8.4.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- The nonnegative (L^2) seminorm, including infinite values. -/
@[expose] public noncomputable def moments_rowL2 {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (f : Y → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ y, f y ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ)

/-- The sum of the nonnegative (L^1) and (L^2) seminorms. -/
@[expose] public noncomputable def moments_rowNorm {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (w : ℝ≥0∞) (f : Y → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ y, f y ∂ν) + w * moments_rowL2 ν f

public theorem moments_rowL2_sq {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (f : Y → ℝ≥0∞) :
    moments_rowL2 ν f ^ (2 : ℕ) = ∫⁻ y, f y ^ (2 : ℕ) ∂ν := by
  rw [moments_rowL2, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

public theorem moments_rowNorm_mono {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (w : ℝ≥0∞) {f g : Y → ℝ≥0∞} (h : ∀ y, f y ≤ g y) :
    moments_rowNorm ν w f ≤ moments_rowNorm ν w g := by
  refine add_le_add (lintegral_mono h) (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  exact lintegral_mono (fun y => pow_le_pow_left' (h y) _)

public theorem moments_rowNorm_smul {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (w c : ℝ≥0∞) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    moments_rowNorm ν w (fun y => c * f y) = c * moments_rowNorm ν w f := by
  simp only [moments_rowNorm, moments_rowL2, lintegral_const_mul _ hf, mul_pow, mul_add]
  rw [lintegral_const_mul _ (hf.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num
  ac_rfl

public theorem moments_rowNorm_add_le {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (w : ℝ≥0∞) {f g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    moments_rowNorm ν w (fun y => f y + g y) ≤ moments_rowNorm ν w f + moments_rowNorm ν w g := by
  unfold moments_rowNorm
  rw [lintegral_add_left hf, add_add_add_comm, ← mul_add]
  apply add_le_add_right
  apply mul_le_mul' le_rfl
  simpa only [moments_rowL2, ENNReal.rpow_two, Pi.add_apply] using
    (ENNReal.lintegral_Lp_add_le (μ := ν) (p := 2) hf.aemeasurable hg.aemeasurable (by norm_num))

public theorem moments_rowNorm_integral_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (w : ℝ≥0∞) [SFinite μ] [SFinite ν]
    {F : X → Y → ℝ≥0∞} (hF : Measurable (fun p : X × Y => F p.1 p.2)) :
    moments_rowNorm ν w (fun y => ∫⁻ x, F x y ∂μ) ≤ ∫⁻ x, moments_rowNorm ν w (F x) ∂μ := by
  have hm (x : X) : Measurable (F x) := hF.comp (measurable_const.prodMk measurable_id)
  have hS : Measurable (fun x => moments_rowL2 ν (F x)) :=
    ((hF.pow_const (2 : ℕ)).lintegral_prod_right').pow_const _
  have hpow : moments_rowL2 ν (fun y => ∫⁻ x, F x y ∂μ) ^ (2 : ℕ) ≤
      (∫⁻ x, moments_rowL2 ν (F x) ∂μ) ^ (2 : ℕ) := by
    let G (p : (X × X) × Y) := F p.1.1 p.2 * F p.1.2 p.2
    have hG : Measurable G :=
      (hF.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hF.comp (measurable_fst.snd.prodMk measurable_snd))
    have hI (y : Y) : (∫⁻ x, F x y ∂μ) ^ (2 : ℕ) = ∫⁻ p, G (p, y) ∂μ.prod μ := by
      rw [pow_two]
      have h : Measurable (fun x => F x y) := hF.comp (measurable_id.prodMk measurable_const)
      exact (lintegral_prod_mul h.aemeasurable h.aemeasurable).symm
    rw [moments_rowL2_sq]
    simp_rw [hI]
    rw [← lintegral_lintegral_swap (μ := μ.prod μ) hG.aemeasurable]
    calc
      _ ≤ ∫⁻ p : X × X, moments_rowL2 ν (F p.1) * moments_rowL2 ν (F p.2) ∂μ.prod μ := by
        apply lintegral_mono
        intro p
        have hpp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
        simpa only [G, Pi.mul_apply, moments_rowL2, ENNReal.rpow_two] using
          ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpp (hm p.1).aemeasurable (hm p.2).aemeasurable
      _ = _ := by rw [lintegral_prod_mul hS.aemeasurable hS.aemeasurable, pow_two]
  have hnorm := (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2 : ℝ))).mp
    (by simpa only [ENNReal.rpow_two] using hpow)
  unfold moments_rowNorm
  rw [lintegral_add_left hF.lintegral_prod_right', lintegral_const_mul _ hS]
  have hh : Measurable (Function.uncurry (fun y x => F x y)) := hF.comp measurable_swap
  rw [lintegral_lintegral_swap (μ := ν) (ν := μ) hh.aemeasurable]
  exact add_le_add_right (mul_le_mul' le_rfl hnorm) _

end KPZ
