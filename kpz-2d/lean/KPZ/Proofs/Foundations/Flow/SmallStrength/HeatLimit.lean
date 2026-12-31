module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Removing a positive heat smoothing time
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Foundations.SmallStrengthProof

private theorem scale_average {r : ℝ} (hr : 0 < r) (h : Height) (x : Plane) :
    (∫ y, heatKernel (r ^ 2) (x - y) * Real.exp (h y)) =
      ∫ z : Plane, heatKernel 1 (-z) * Real.exp (h (x + r • z)) := by
  let f (z : Plane) := heatKernel (r ^ 2) (-z) * Real.exp (h (x + z))
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane) f r (hR := hr.le)
  have hd : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hd, smul_eq_mul] at hs
  have hscale (z : Plane) : heatKernel (r ^ 2) (-(r • z)) =
      (r ^ 2)⁻¹ * heatKernel 1 (-z) := by
    rw [heatKernel, heatKernel, norm_neg, norm_neg, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
    have he : r ^ 2 * ‖z‖ ^ 2 / (2 * r ^ 2) = ‖z‖ ^ 2 / (2 * 1) := by
      field_simp
    rw [neg_div, neg_div, he]
    field_simp [Real.pi_ne_zero]
  have hfun (z : Plane) : f (r • z) =
      (r ^ 2)⁻¹ * (heatKernel 1 (-z) * Real.exp (h (x + r • z))) := by
    dsimp only [f]
    rw [hscale, mul_assoc]
  simp_rw [hfun, integral_const_mul] at hs
  rw [← integral_add_left_eq_self x (μ := volume)
    (f := fun y => heatKernel (r ^ 2) (x - y) * Real.exp (h y))]
  simp only [sub_add_cancel_left]
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hr.ne')) hs).symm

/-- Gaussian approximate identity for bounded continuous heights. -/
public theorem smoothed_tendsto {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hr0 : Tendsto r atTop (𝓝 0)) {h : Height} {C : ℝ} (hC : ∀ z, |h z| ≤ C) (x : Plane) :
    Tendsto (fun n => smoothedHeight (r n ^ 2) h x) atTop (𝓝 (h x)) := by
  let k (z : Plane) := heatKernel 1 (-z)
  have hk : Integrable k := by
    simpa only [zero_sub] using HeightHeat.kernel_integrable (by norm_num : (0 : ℝ) < 1) 0
  have hmass : ∫ z, k z = 1 := by
    simpa only [zero_sub] using HeightHeat.kernel_mass (by norm_num : (0 : ℝ) < 1) 0
  have hkc : Continuous k := by
    unfold k heatKernel
    fun_prop
  have hlim : Tendsto (fun n => ∫ z : Plane, k z * Real.exp (h (x + r n • z))) atTop
      (𝓝 (∫ z, k z * Real.exp (h x))) := by
    apply tendsto_integral_of_dominated_convergence (fun z => Real.exp C * k z)
    · intro n
      exact (hkc.mul (Real.continuous_exp.comp (h.continuous.comp (by fun_prop)))).aestronglyMeasurable
    · exact hk.const_mul _
    · intro n
      refine ae_of_all _ fun z => ?_
      have hkz : 0 ≤ k z := (HeightHeat.kernel_pos (by norm_num) _).le
      rw [Real.norm_of_nonneg (mul_nonneg hkz (Real.exp_pos _).le), mul_comm (Real.exp C)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (hC _))) hkz
    · refine ae_of_all _ fun z => ?_
      have hz := (tendsto_const_nhds (x := x)).add (hr0.smul_const z)
      rw [zero_smul, add_zero] at hz
      exact ((Real.continuous_exp.continuousAt.comp h.continuous.continuousAt).tendsto.comp hz).const_mul _
  rw [integral_mul_const, hmass, one_mul] at hlim
  have hlog := (Real.continuousAt_log (Real.exp_ne_zero (h x))).tendsto.comp hlim
  rw [Real.log_exp] at hlog
  exact hlog.congr (fun n => by rw [smoothedHeight, scale_average (hr n)]; rfl)

end KPZ.Foundations.SmallStrengthProof
