module

public import Phi44.Defs.P1b.Noise
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# An adjustable bound for the inverse-square kernel

The near-ball integral grows as the square of its radius. Outside
the ball the kernel is bounded by the inverse square of that radius.
-/

open Filter MeasureTheory Set Metric

namespace Phi44.Proofs

/-- The locally integrable part of the inverse-square kernel. -/
@[expose] public noncomputable def ouTestNearKernel (w : Space) : ℝ :=
  (ball (0 : Space) 1).indicator (fun z => (‖z‖ ^ 2)⁻¹) w

private theorem ouTestNearKernel_nonneg (w : Space) : 0 ≤ ouTestNearKernel w := by
  apply indicator_nonneg
  intro z _
  positivity

private theorem ouTestNearKernel_integrable : Integrable ouTestNearKernel := by
  have hd : Module.finrank ℝ Space = 4 := by simp [Space]
  have hi : IntegrableOn (fun z : Space => (‖z‖ ^ 2)⁻¹) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2)
      (by rw [hd]; norm_num) (by rw [hd]; norm_num) ?_ (by fun_prop)
    filter_upwards with z
    rw [one_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_two, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  exact hi.integrable_indicator measurableSet_ball

/-- The factor from integrating the inverse-square kernel on the unit ball. -/
@[expose] public noncomputable def ouTestGreenUnit : ℝ := ∫ w : Space, ouTestNearKernel w

/-- The unit-ball kernel integral is nonnegative. -/
public theorem ou_testGreenUnit_nonneg : 0 ≤ ouTestGreenUnit :=
  integral_nonneg ouTestNearKernel_nonneg

/-- A bounded integrable test has a finite inverse-square potential.
The near and far contributions can use any positive splitting radius. -/
public theorem ou_test_green_kernel_le {f : Space → ℝ} (hf : Integrable f)
    {A d : ℝ} (hd : 0 < d) (hb : ∀ᵐ v ∂volume, |f v| ≤ A) (u : Space) :
    Integrable (fun v => |f v| / ‖v - u‖ ^ 2) ∧
      (∫ v, |f v| / ‖v - u‖ ^ 2) ≤ A * (d ^ 2 * ouTestGreenUnit) +
        (d ^ 2)⁻¹ * ∫ v, |f v| := by
  let K := fun v : Space => (d ^ 2)⁻¹ * ouTestNearKernel (d⁻¹ • (v - u))
  have hiK : Integrable K := by
    have hi := ouTestNearKernel_integrable.comp_smul (inv_ne_zero hd.ne')
    exact (((measurePreserving_add_right volume (-u)).integrable_comp_of_integrable hi).const_mul ((d ^ 2)⁻¹)).congr
      (Eventually.of_forall fun v => by simp only [K, Function.comp_apply, sub_eq_add_neg])
  have heK : (∫ v, K v) = d ^ 2 * ouTestGreenUnit := by
    unfold K
    rw [integral_const_mul]
    simp only [sub_eq_add_neg]
    rw [integral_add_right_eq_self (f := fun z : Space => ouTestNearKernel (d⁻¹ • z)),
      Measure.integral_comp_smul_of_nonneg volume _ _ (hR := inv_nonneg.mpr hd.le)]
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul, ← mul_assoc]
    change (d ^ 2)⁻¹ * d ^ 4 * ouTestGreenUnit = _
    field_simp [hd.ne']
  have hh (v : Space) (hv : |f v| ≤ A) :
      |f v| / ‖v - u‖ ^ 2 ≤ A * K v + (d ^ 2)⁻¹ * |f v| := by
    by_cases h : ‖v - u‖ < d
    · have h' : d⁻¹ • (v - u) ∈ ball (0 : Space) 1 := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
          inv_mul_eq_div]
        exact (div_lt_one hd).mpr h
      have hK : K v = (‖v - u‖ ^ 2)⁻¹ := by
        unfold K ouTestNearKernel
        rw [indicator_of_mem h', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
          mul_pow, inv_pow, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hd.ne'), one_mul]
      rw [hK, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right hv (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · have hd' : d ≤ ‖v - u‖ := le_of_not_gt h
      have h' : 1 ≤ ‖d⁻¹ • (v - u)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_eq_div]
        exact (le_div_iff₀ hd).mpr (by simpa only [one_mul] using hd')
      have hK : K v = 0 := by
        unfold K ouTestNearKernel
        rw [indicator_of_notMem (by simpa only [mem_ball, dist_zero_right, not_lt] using h'), mul_zero]
      rw [hK, mul_zero, zero_add, div_eq_mul_inv, mul_comm ((d ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ hd.le hd' 2)) (abs_nonneg _)
  have hDom : Integrable (fun v => A * K v + (d ^ 2)⁻¹ * |f v|) :=
    (hiK.const_mul A).add (hf.abs.const_mul _)
  have hAe := hb.mono hh
  have hig : Integrable (fun v => |f v| / ‖v - u‖ ^ 2) := by
    have hden : Continuous (fun v : Space => ‖v - u‖ ^ 2) := by fun_prop
    apply hDom.mono' (hf.abs.aemeasurable.div hden.measurable.aemeasurable).aestronglyMeasurable
    filter_upwards [hAe] with v hv
    change ‖|f v| / ‖v - u‖ ^ 2‖ ≤ _
    rwa [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))]
  refine ⟨hig, (integral_mono_ae hig hDom hAe).trans_eq ?_⟩
  rw [integral_add (hiK.const_mul A) (hf.abs.const_mul _), integral_const_mul]
  change A * (∫ v, K v) + (∫ v, (d ^ 2)⁻¹ * |f v|) = _
  rw [heK, integral_const_mul]

end Phi44.Proofs
