module

public import KPZ.Defs.SHF.MeasureOps
public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Smoothed logarithms and maximisers of the measures `e^{h - c} dx`

For a measurable `h` bounded above and a constant `c`, the measure `ν = e^{h(x) - c} dx` has
`F_b(ν, y) = F_b(h, y) - c` and `m^y_b(ν) = m^y_b(h)` (`paper-shf/sections/01-introduction.tex`,
(e.intro.F)). These identities connect `measureHeight`, `measureMaximiser` (of the SHF paper)
with `smoothedHeight`, `maximiser` (of the companion papers), used for Lemma 4.3.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF.UniformBoundsProof

open Foundations.HeightHeat

/-- `∫ p_b(y - x) e^{h(x) - c} dx = e^{F_b(h, y) - c}`. -/
public theorem heatMass_withDensity {b : ℝ} (hb : 0 < b) {h : Plane → ℝ} (hm : Measurable h)
    {C : ℝ} (hC : ∀ x, h x ≤ C) (c : ℝ) (y : Plane) :
    heatMass b (volume.withDensity fun x => ENNReal.ofReal (Real.exp (h x - c))) y =
      ENNReal.ofReal (Real.exp (smoothedHeight b h y - c)) := by
  have hI := average_integrable hb hm hC y
  have hpos := average_pos hb hm hC y
  have hf : Measurable fun x => ENNReal.ofReal (Real.exp (h x - c)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hm.sub_const c))
  have hg : Measurable fun x : Plane => ENNReal.ofReal (heatKernel b (y - x)) := by
    unfold heatKernel
    fun_prop
  calc heatMass b (volume.withDensity fun x => ENNReal.ofReal (Real.exp (h x - c))) y
      = ∫⁻ x, ENNReal.ofReal (heatKernel b (y - x) * Real.exp (h x) * Real.exp (-c)) := by
        unfold heatMass
        rw [lintegral_withDensity_eq_lintegral_mul _ hf hg]
        refine lintegral_congr fun x => ?_
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, sub_eq_add_neg, Real.exp_add]
        congr 1
        ring
    _ = ENNReal.ofReal (∫ x, heatKernel b (y - x) * Real.exp (h x) * Real.exp (-c)) :=
        (ofReal_integral_eq_lintegral_ofReal (hI.mul_const _)
          (ae_of_all _ fun x => by
            have := kernel_pos hb (y - x)
            positivity)).symm
    _ = _ := by
        rw [integral_mul_const, smoothedHeight, sub_eq_add_neg (Real.log _), Real.exp_add,
          Real.exp_log hpos]

/-- `F_b(e^{h - c} dx, y) = F_b(h, y) - c`. -/
public theorem measureHeight_withDensity {b : ℝ} (hb : 0 < b) {h : Plane → ℝ} (hm : Measurable h)
    {C : ℝ} (hC : ∀ x, h x ≤ C) (c : ℝ) (y : Plane) :
    measureHeight b (volume.withDensity fun x => ENNReal.ofReal (Real.exp (h x - c))) y =
      smoothedHeight b h y - c := by
  rw [measureHeight, heatMass_withDensity hb hm hC c y,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- `m^y_b(e^{h - c} dx) = m^y_b(h)`. -/
public theorem measureMaximiser_withDensity {b : ℝ} (hb : 0 < b) {h : Plane → ℝ}
    (hm : Measurable h) {C : ℝ} (hC : ∀ x, h x ≤ C) (c : ℝ) (y : Plane) :
    measureMaximiser b (volume.withDensity fun x => ENNReal.ofReal (Real.exp (h x - c))) y =
      maximiser b h y := by
  have hf : Measurable fun x => ENNReal.ofReal (Real.exp (h x - c)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hm.sub_const c))
  have hg : Measurable fun x : Plane => ENNReal.ofReal (heatKernel b (y - x)) := by
    unfold heatKernel
    fun_prop
  have hE := Real.exp_pos (smoothedHeight b h y - c)
  rw [measureMaximiser, heatMass_withDensity hb hm hC c y, ← withDensity_mul _ hf hg,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hE).ne'), maximiser]
  congr 1
  funext x
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_inv_of_pos hE, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hE.le)]
  congr 1
  rw [Real.exp_sub, Real.exp_sub, Real.exp_sub]
  field_simp

end KPZ.SHF.UniformBoundsProof
