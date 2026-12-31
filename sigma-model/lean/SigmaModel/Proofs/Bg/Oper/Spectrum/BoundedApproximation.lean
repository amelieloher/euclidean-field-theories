module

public import SigmaModel.Statements.Bg.Oper.Spectrum
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Linarith

/-!
# Bounded continuous approximation

`SpectrumBoundedApproximation` supplies the approximation used in the Borel
calculus for L219–L226. The radial truncation enforces the prescribed bound.
The density step for continuous functions is adapted from the formalization of the four-dimensional model,
`archive/v1/Phi44/Spectral/Borel.lean`.

-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

namespace SigmaModel.Bg

open Spectrum

private noncomputable def truncate (C : ℝ) (z : ℂ) : ℂ :=
  (C / max C ‖z‖) • z

private theorem continuous_truncate {C : ℝ} (hC : 0 < C) : Continuous (truncate C) := by
  exact (continuous_const.div (continuous_const.max continuous_norm)
    (fun z => (hC.trans_le (le_max_left C ‖z‖)).ne')).smul continuous_id

private theorem norm_truncate_le {C : ℝ} (hC : 0 < C) (z : ℂ) :
    ‖truncate C z‖ ≤ C := by
  have hd := hC.trans_le (le_max_left C ‖z‖)
  rw [truncate, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hC.le hd.le)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le

private theorem truncate_error {C : ℝ} (hC : 0 < C) (z w : ℂ) (hw : ‖w‖ ≤ C) :
    ‖truncate C z - w‖ ≤ 2 * ‖z - w‖ := by
  by_cases hz : ‖z‖ ≤ C
  · rw [truncate, max_eq_left hz, div_self hC.ne', one_smul]
    linarith [norm_nonneg (z - w)]
  · have hcz : C < ‖z‖ := lt_of_not_ge hz
    have hz' := hC.trans hcz
    have he : ‖truncate C z - z‖ = ‖z‖ - C := by
      rw [truncate, max_eq_right hcz.le]
      have hsub : (C / ‖z‖) • z - z = (C / ‖z‖ - 1) • z := by
        rw [sub_smul, one_smul]
      rw [hsub, norm_smul,
        Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((div_le_one hz').mpr hcz.le))]
      simp only [neg_sub, sub_mul, one_mul, div_mul_cancel₀ _ hz'.ne']
    calc
      ‖truncate C z - w‖ ≤ ‖truncate C z - z‖ + ‖z - w‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ 2 * ‖z - w‖ := by rw [he]; linarith [norm_sub_norm_le z w]

/-- Bounded complex continuous approximations in each scalar (L^2) space. -/
theorem SpectrumBoundedApproximation.proof : SpectrumBoundedApproximation.Stmt := by
  intro ν _ m C hm hC hb
  rcases hC.eq_or_lt with hC | hC
  · subst C
    have hzero (x : ResolventInterval) : m x = 0 := norm_eq_zero.mp (le_antisymm (hb x)
      (norm_nonneg _))
    exact ⟨fun _ => 0, by simp, by simp [hzero]⟩
  have hp : MemLp m (ENNReal.ofReal 2) ν :=
    MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)
  have happrox (n : ℕ) : ∃ g : ResolventInterval →ᵇ ℂ,
      (∫ x, ‖m x - g x‖ ^ 2 ∂ν) ≤ ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨g, hg, _⟩ := hp.exists_boundedContinuous_integral_rpow_sub_le two_pos
      (show 0 < ((n : ℝ) + 1)⁻¹ by positivity)
    exact ⟨g, by simpa only [Real.rpow_two] using hg⟩
  choose g hg using happrox
  let a (n : ℕ) : C(ResolventInterval, ℂ) :=
    ⟨fun x => truncate C (g n x), (continuous_truncate hC).comp (g n).continuous⟩
  refine ⟨a, fun n x => norm_truncate_le hC _, ?_⟩
  have ht : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul (4 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => sq_nonneg _) fun n => ?_
  have hi : Integrable (fun x => 4 * ‖m x - g n x‖ ^ 2) ν := by
    refine (integrable_const (4 * (C + ‖g n‖) ^ 2)).mono'
      ((hm.sub (g n).continuous.measurable).norm.pow_const 2 |>.const_mul 4).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hb x) ((g n).norm_coe_le_norm x))) _) (by norm_num)
  calc
    (∫ x, ‖a n x - m x‖ ^ 2 ∂ν) ≤ ∫ x, 4 * ‖m x - g n x‖ ^ 2 ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi
        (ae_of_all _ fun x => ?_)
      have h := pow_le_pow_left₀ (norm_nonneg _) (truncate_error hC (g n x) (m x) (hb x)) 2
      change ‖truncate C (g n x) - m x‖ ^ 2 ≤ 4 * ‖m x - g n x‖ ^ 2
      rw [norm_sub_rev (m x) (g n x)]
      nlinarith only [h]
    _ ≤ 4 * ((n : ℝ) + 1)⁻¹ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hg n) (by norm_num)

end SigmaModel.Bg
