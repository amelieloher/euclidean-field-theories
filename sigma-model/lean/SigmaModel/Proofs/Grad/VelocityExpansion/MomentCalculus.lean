module

public import SigmaModel.Proofs.Grad.PositiveForms.Moments
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Moment calculus for GradVelocityExpansion
P2:L3357–3379. Real-valued Lp estimates for power and product errors.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.GradVelocityExpansion

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [NormedAddCommGroup E] [NormedAddCommGroup F]

open GradVelocityPositiveForms

theorem moment_power {p : ℝ≥0} {n : ℕ} {f : Ω → E} {A : ℝ} (hn : 0 < n)
    (hf : MomentBound μ (p * n) f A) :
    MomentBound μ p (fun z => ‖f z‖ ^ n) (A ^ n) := by
  have he : eLpNorm (fun z => ‖f z‖ ^ n) (p : ℝ≥0∞) μ =
      eLpNorm f ((p * n : ℝ≥0) : ℝ≥0∞) μ ^ n := by
    rw [← ENNReal.rpow_natCast, ENNReal.coe_mul, ENNReal.coe_natCast]
    simpa only [Real.rpow_natCast, ENNReal.ofReal_natCast] using
      eLpNorm_norm_rpow f hf.mem.aestronglyMeasurable (show (0 : ℝ) < n by exact_mod_cast hn)
  refine ⟨?_, ?_⟩
  · rw [MemLp, he]
    exact ENNReal.pow_lt_top hf.mem.eLpNorm_ne_top.lt_top
  · rw [euclidLp, he, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ (lp_nonneg _ _) hf.bound _

theorem norm_integral_le_lp_two [IsProbabilityMeasure μ] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Ω → E} (hf : MemLp f 2 μ) :
    ‖∫ z, f z ∂μ‖ ≤ euclidLp μ 2 f := by
  have h1 : MemLp f 1 μ := hf.mono_exponent (by norm_num)
  calc
    _ ≤ ∫ z, ‖f z‖ ∂μ := MeasureTheory.norm_integral_le_integral_norm _
    _ = euclidLp μ 1 f := by
      simpa using integral_norm_pow (n := 1) (by decide) (by simpa using h1)
    _ ≤ _ := lp_lower (q := 2) (by simpa using hf) (by norm_num)

theorem integral_norm_mul_le {f : Ω → E} {g : Ω → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ z, ‖f z‖ * ‖g z‖ ∂μ) ≤ euclidLp μ 2 f * euclidLp μ 2 g := by
  have h := real_inner_le_norm (hf.norm.toLp (fun z => ‖f z‖))
    (hg.norm.toLp (fun z => ‖g z‖))
  rw [Lp.norm_toLp, Lp.norm_toLp, L2.inner_def, eLpNorm_norm _ hf.aestronglyMeasurable,
    eLpNorm_norm _ hg.aestronglyMeasurable] at h
  refine le_of_eq_of_le (integral_congr_ae ?_) h
  filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂, Real.inner_apply, mul_comm]

theorem integral_error_le {f : Ω → ℝ} {g : Ω → E} {h : Ω → F} {A : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) (hA : 0 ≤ A)
    (hbound : ∀ᵐ z ∂μ, |f z| ≤ A * (‖g z‖ * ‖h z‖)) :
    Integrable f μ ∧ |∫ z, f z ∂μ| ≤ A * (euclidLp μ 2 g * euclidLp μ 2 h) := by
  have hm := (hg.norm.integrable_mul hh.norm).const_mul A
  have hfi := hm.mono' hf hbound
  refine ⟨hfi, abs_integral_le_integral_abs.trans ?_⟩
  calc
    _ ≤ ∫ z, A * (‖g z‖ * ‖h z‖) ∂μ := integral_mono_ae hfi.abs hm hbound
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_norm_mul_le hg hh) hA

end SigmaModel.GradVelocityExpansion
