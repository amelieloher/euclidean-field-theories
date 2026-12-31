module

public import SigmaModel.Proofs.Field.Laws.Past
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Integrated distant past, L8148–L8153 and L8236. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel

private theorem negative_tail_integral (S : ℝ) (hS : 0 < S) :
    IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹) (Iio (-S)) ∧
      (∫ u in Iio (-S), (u ^ 2)⁻¹) = S⁻¹ := by
  have hpos : IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹) (Ioi S) := by
    apply (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hS).congr_fun
    intro u hu
    change u ^ (-2 : ℝ) = (u ^ 2)⁻¹
    rw [Real.rpow_neg (le_of_lt (hS.trans hu)), Real.rpow_two]
    exact measurableSet_Ioi
  have hn := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun u : ℝ => (u ^ 2)⁻¹)
    (s := Ioi S)).mpr hpos
  have he : Neg.neg ⁻¹' Ioi S = Iio (-S) := by ext u; simp
  rw [he] at hn
  refine ⟨by simpa [Function.comp_def] using hn, ?_⟩
  rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
  simp only [neg_sq]
  calc
    _ = ∫ u in Ioi S, u ^ (-2 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      change (u ^ 2)⁻¹ = u ^ (-2 : ℝ)
      rw [Real.rpow_neg (le_of_lt (hS.trans hu)), Real.rpow_two]
    _ = S⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hS]
      norm_num [Real.rpow_neg hS.le]

/-- A per-time (L^2) section bound of order (1/|u|) implies the
(S^{-1/2}) norm of the integrated tail. -/
theorem time_tail_eLpNorm_le {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    (g : ℝ × X → ℝ) (S A : ℝ) (hS : 0 < S) (hA : 0 ≤ A)
    (hg : MemLp g 2 ((volume : Measure ℝ).prod ν))
    (hsec : ∀ u < -S, MemLp (fun x => g (u, x)) 2 ν ∧
      eLpNorm (fun x => g (u, x)) 2 ν ≤ ENNReal.ofReal (A / (-u))) :
    eLpNorm ((Prod.fst ⁻¹' Iio (-S)).indicator g) 2
      ((volume : Measure ℝ).prod ν) ≤ ENNReal.ofReal (A / Real.sqrt S) := by
  let U : Set (ℝ × X) := Prod.fst ⁻¹' Iio (-S)
  let D : ℝ → ℝ := fun u => ∫ x, g (u, x) ^ 2 ∂ν
  have hU : MeasurableSet U := measurable_fst measurableSet_Iio
  have htail := hg.indicator hU
  have hD : Integrable D := hg.integrable_sq.integral_prod_left
  have hsec' (u : ℝ) (hu : u < -S) : D u ≤ A ^ 2 * (u ^ 2)⁻¹ := by
    obtain ⟨hgu, hb⟩ := hsec u hu
    have hu' : 0 < -u := by linarith
    rw [hgu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hb
    norm_num only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at hb
    simp only [Real.rpow_two, sq_abs] at hb
    rw [← Real.sqrt_eq_rpow] at hb
    have h := (ENNReal.ofReal_le_ofReal_iff (div_nonneg hA hu'.le)).mp hb
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (D u)) h 2
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), div_pow, neg_sq, div_eq_mul_inv] at hh
    exact hh
  have hsq : (∫ z, (U.indicator g z) ^ 2 ∂(volume : Measure ℝ).prod ν) ≤ A ^ 2 / S := by
    rw [integral_prod _ htail.integrable_sq]
    have he (u : ℝ) : (∫ x, (U.indicator g (u, x)) ^ 2 ∂ν) =
        (Iio (-S)).indicator D u := by
      by_cases hu : u ∈ Iio (-S)
      · simp [U, hu, D]
      · simp [U, hu]
    simp_rw [he]
    rw [integral_indicator measurableSet_Iio]
    obtain ⟨hi, hval⟩ := negative_tail_integral S hS
    calc
      _ ≤ ∫ u in Iio (-S), A ^ 2 * (u ^ 2)⁻¹ :=
        setIntegral_mono_on hD.integrableOn (hi.const_mul _) measurableSet_Iio hsec'
      _ = _ := by rw [integral_const_mul, hval, div_eq_mul_inv]
  rw [htail.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  simp only [Real.rpow_two, sq_abs]
  rw [← Real.sqrt_eq_rpow]
  apply ENNReal.ofReal_le_ofReal
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_div (sq_nonneg A), Real.sqrt_sq hA])

/-- The early Gaussian tail of the anchored heat profile has the rate used in L8236. -/
theorem field_limit_kernel_tail (h : E2 → ℝ) (hh : IsAnchorWeight h)
    (T ρ : ℝ) (hT : 0 ≤ T) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E2 → ℝ) (A : ℝ), 0 ≤ A →
      MemLp f 2 volume → eLpNorm f 1 volume ≤ ENNReal.ofReal A →
      (∀ x, ρ < ‖x‖ → f x = 0) →
      ∀ t ∈ Icc 0 T, ∀ S : ℝ, 1 ≤ S →
        eLpNorm ((Prod.fst ⁻¹' Iio (-S)).indicator (limitKernel h t f)) 2 volume ≤
          ENNReal.ofReal (C * A / Real.sqrt S) := by
  obtain ⟨C, hC, hb⟩ := FieldPast.proof h hh T ρ hT hρ
  refine ⟨C, hC, ?_⟩
  intro f A hA hf hfA hsupport t ht S hS
  obtain ⟨hg, hs, -⟩ := hb f hf hsupport t ht
  rw [Measure.volume_eq_prod] at hg ⊢
  apply time_tail_eLpNorm_le _ _ _ _ (by linarith) (mul_nonneg hC.le hA) hg
  intro u hu
  have hu' : 0 < -u := by linarith
  obtain ⟨_, hmem, _, hbound⟩ := hs (-u) (by linarith : 1 ≤ -u)
  simp only [neg_neg] at hmem hbound
  refine ⟨hmem, ?_⟩
  have hbound' : ENNReal.ofReal (-u) * eLpNorm (fun x => limitKernel h t f (u, x)) 2 volume
      ≤ ENNReal.ofReal (C * A) := by
    calc
      _ ≤ ENNReal.ofReal C * eLpNorm f 1 volume :=
        (le_add_of_nonneg_left bot_le).trans hbound
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal A := mul_le_mul' le_rfl hfA
      _ = _ := (ENNReal.ofReal_mul hC.le).symm
  have he : ENNReal.ofReal (-u) * ENNReal.ofReal (C * A / -u) =
      ENNReal.ofReal (C * A) := by
    rw [← ENNReal.ofReal_mul hu'.le, mul_comm, div_mul_cancel₀ _ hu'.ne']
  rw [← he] at hbound'
  rw [mul_comm (ENNReal.ofReal (-u)) _, mul_comm (ENNReal.ofReal (-u)) _] at hbound'
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hu').ne'
    ENNReal.ofReal_ne_top).mp hbound'

end SigmaModel
