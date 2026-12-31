module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-! The free initial-point tail of Lemma 8.11, Step 5. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.BoundedInputProof

open Foundations.HeightHeat

/-- At every center, comparison with the tilted heat kernel at twice the duration
preserves the Gaussian decay outside the disk. -/
public theorem maximiser_tail {s T D : ℝ} (hs : 0 < s) (hT : s ≤ 2 * T) (hD : 0 ≤ D)
    {g : Plane → ℝ} (hg : Measurable g) {B : ℝ} (hgB : ∀ x, g x ≤ B) (y : Plane) :
    maximiser s g y {x | D < ‖x - y‖} ≤
      ENNReal.ofReal (2 * Real.exp (smoothedHeight (2 * s) g y -
        smoothedHeight s g y - D ^ 2 / (8 * T))) := by
  have hT0 : 0 < T := by linarith
  have hset : MeasurableSet {x : Plane | D < ‖x - y‖} :=
    measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
  let A := smoothedHeight (2 * s) g y - smoothedHeight s g y - D ^ 2 / (8 * T)
  let f (x : Plane) := ENNReal.ofReal (heatKernel (2 * s) (y - x) *
    Real.exp (g x - smoothedHeight (2 * s) g y))
  have hf : Measurable f := by unfold f heatKernel; fun_prop
  have hdensity (x : Plane) (hx : x ∈ {x | D < ‖x - y‖}) :
      heatKernel s (y - x) * Real.exp (g x - smoothedHeight s g y) ≤
        (2 * Real.exp A) * (heatKernel (2 * s) (y - x) *
          Real.exp (g x - smoothedHeight (2 * s) g y)) := by
    have hDx : D ^ 2 ≤ ‖y - x‖ ^ 2 := by
      rw [← norm_neg (y - x), neg_sub]
      exact pow_le_pow_left₀ hD hx.le 2
    have hgauss : D ^ 2 / (8 * T) ≤ ‖y - x‖ ^ 2 / (4 * s) := calc
      _ ≤ D ^ 2 / (4 * s) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right hDx (by positivity)
    simp only [heatKernel]
    rw [mul_assoc ((2 * Real.pi * s)⁻¹), ← Real.exp_add]
    have hnorm : (2 * Real.pi * s)⁻¹ = 2 * (2 * Real.pi * (2 * s))⁻¹ := by
      field_simp [Real.pi_ne_zero]
    rw [hnorm]
    have hrearrange :
        2 * Real.exp A *
            ((2 * Real.pi * (2 * s))⁻¹ *
              Real.exp (-‖y - x‖ ^ 2 / (2 * (2 * s))) *
              Real.exp (g x - smoothedHeight (2 * s) g y)) =
          (2 * (2 * Real.pi * (2 * s))⁻¹) *
            Real.exp (A + -‖y - x‖ ^ 2 / (2 * (2 * s)) +
              (g x - smoothedHeight (2 * s) g y)) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    rw [hrearrange]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    have he : ‖y - x‖ ^ 2 / (2 * s) = 2 * (‖y - x‖ ^ 2 / (4 * s)) := by ring
    rw [neg_div, neg_div, he, show 2 * (2 * s) = 4 * s by ring]
    dsimp only [A]
    linarith only [hgauss]
  rw [maximiser, withDensity_apply _ hset]
  have hbound :
      ∫⁻ x in {x : Plane | D < ‖x - y‖},
        ENNReal.ofReal (heatKernel s (y - x) * Real.exp (g x - smoothedHeight s g y)) ≤
        ENNReal.ofReal (2 * Real.exp A) *
          ∫⁻ x in {x : Plane | D < ‖x - y‖}, f x := by
    rw [← lintegral_const_mul _ hf]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hset] with x hx
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hdensity x hx)
  have hfull : (∫⁻ x, f x) = 1 := by
    have hu := (maximiser_probability (by positivity : 0 < 2 * s) hg hgB y).measure_univ
    change (volume.withDensity f) univ = 1 at hu
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hu
  refine hbound.trans ?_
  change _ ≤ ENNReal.ofReal (2 * Real.exp A)
  have hle : (∫⁻ x in {x : Plane | D < ‖x - y‖}, f x) ≤ 1 :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq hfull
  exact (mul_le_mul_of_nonneg_left hle (show 0 ≤ ENNReal.ofReal (2 * Real.exp A) by positivity)).trans_eq (mul_one _)

end KPZ.BoundedInputProof
