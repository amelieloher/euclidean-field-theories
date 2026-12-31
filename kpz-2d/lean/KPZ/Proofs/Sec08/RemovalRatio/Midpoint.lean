module

public import KPZ.Defs.Plane
import KPZ.Proofs.Foundations.Split.Density
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The midpoint of a bridge with a Gaussian insertion

The ordinary midpoint has variance `h / 2` per coordinate. Inserting the factor
from Lemma 8.5 changes the variance to `h / (2 + h)` (Step 1 of the proof of Lemma 8.5).
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Removal

/-- At the midpoint of a bridge with two halves of length `h`, the joining
density is the planar heat density of variance `h / 2`, centered at the mean
of the endpoints. -/
public theorem ratio_midpoint_heat {h : ℝ} (hh : 0 < h) (x y u : Plane) :
    heatKernel h (u - x) * heatKernel h (y - u) / heatKernel (2 * h) (y - x) =
      heatKernel (h / 2) (u - (1 / 2 : ℝ) • (x + y)) := by
  have hh' : h + h = 2 * h := by ring
  have hvar : h * h / (h + h) = h / 2 := by rw [hh']; field_simp
  have hmid : x + (h / (h + h)) • (y - x) = (1 / 2 : ℝ) • (x + y) := by
    have hhalf : h / (h + h) = 1 / 2 := by rw [hh']; field_simp
    rw [hhalf]
    module
  have h := Foundations.split_heat_ratio h h hh hh x y u
  rw [hmid, hvar, hh'] at h
  exact h

/-- Completing the square for the insertion gives a constant independent of
the integration variable and a new planar heat density. -/
public theorem ratio_heat_insert {s : ℝ} (hs : 0 < s) (a q u : Plane) :
    heatKernel s (u - a) * Real.exp (-‖u - q‖ ^ 2 / 2) =
      (2 * Real.pi * heatKernel (1 + s) (q - a)) *
        heatKernel (s / (1 + s)) (u - ((1 + s)⁻¹ • (a + s • q))) := by
  have h₁ : 0 < 1 + s := by positivity
  have h₂ : heatKernel 1 (q - u) * (2 * Real.pi) = Real.exp (-‖u - q‖ ^ 2 / 2) := by
    unfold heatKernel
    rw [norm_sub_rev]
    field_simp [Real.pi_ne_zero]
  have hm : a + (s / (s + 1)) • (q - a) = (1 + s)⁻¹ • (a + s • q) := by
    have ha : 1 - s / (s + 1) = (1 + s)⁻¹ := by field_simp; ring
    have hq : s / (s + 1) = (1 + s)⁻¹ * s := by field_simp; ring
    calc
      _ = (1 - s / (s + 1)) • a + (s / (s + 1)) • q := by module
      _ = _ := by rw [ha, hq, ← smul_smul, ← smul_add]
  have hj := Foundations.split_heat_ratio s 1 hs zero_lt_one a q u
  rw [mul_one, hm, add_comm s 1] at hj
  have hp : heatKernel (1 + s) (q - a) ≠ 0 := by
    unfold heatKernel
    positivity
  have heq := (div_eq_iff hp).1 hj
  rw [← h₂, ← mul_assoc, heq]
  ac_rfl

/-- Integration of the two independent Gaussian midpoint densities after
passing to the difference of the midpoints. -/
public theorem ratio_midpoint_difference {s : ℝ} (hs : 0 < s) (a a' : Plane)
    {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, ∫⁻ u', ENNReal.ofReal (heatKernel s (u - a)) *
      ENNReal.ofReal (heatKernel s (u' - a')) * F (u - u')) =
    ∫⁻ z, ENNReal.ofReal (heatKernel (2 * s) (z - (a - a'))) * F z := by
  have hp (u : Plane) : Measurable (fun z : Plane => u - z) := measurable_const.sub measurable_id
  have hk : Measurable (heatKernel s) :=
    resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id)
  have he (u : Plane) : (∫⁻ u', ENNReal.ofReal (heatKernel s (u - a)) *
      ENNReal.ofReal (heatKernel s (u' - a')) * F (u - u')) =
      ∫⁻ z, ENNReal.ofReal (heatKernel s (u - a)) *
        ENNReal.ofReal (heatKernel s (u - z - a')) * F z := by
    let ψ (u' : Plane) := ENNReal.ofReal (heatKernel s (u - a)) *
      ENNReal.ofReal (heatKernel s (u' - a')) * F (u - u')
    have hψ : Measurable ψ :=
      (measurable_const.mul (ENNReal.measurable_ofReal.comp (hk.comp (measurable_id.sub_const _)))).mul
        (hF.comp (hp u))
    have hh := (Measure.measurePreserving_sub_left volume u).lintegral_comp_emb
      (Homeomorph.subLeft u).measurableEmbedding ψ
    simpa only [ψ, Function.comp_apply, sub_sub_cancel] using hh.symm
  simp_rw [he]
  have hm₁ : Measurable (fun p : Plane × Plane => heatKernel s (p.1 - a)) :=
    hk.comp (measurable_fst.sub_const _)
  have hm₂ : Measurable (fun p : Plane × Plane => heatKernel s (p.1 - p.2 - a')) :=
    hk.comp ((measurable_fst.sub measurable_snd).sub_const _)
  have hm : Measurable (fun p : Plane × Plane =>
      ENNReal.ofReal (heatKernel s (p.1 - a)) *
      ENNReal.ofReal (heatKernel s (p.1 - p.2 - a')) * F p.2) :=
    ((ENNReal.measurable_ofReal.comp hm₁).mul (ENNReal.measurable_ofReal.comp hm₂)).mul
      (hF.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro z
  have hprod : Measurable (fun u : Plane =>
      ENNReal.ofReal (heatKernel s (u - a)) * ENNReal.ofReal (heatKernel s (u - z - a'))) :=
    (ENNReal.measurable_ofReal.comp (hk.comp (measurable_id.sub_const _))).mul
      (ENNReal.measurable_ofReal.comp (hk.comp ((measurable_id.sub_const _).sub_const _)))
  rw [lintegral_mul_const _ hprod]
  congr 1
  let ψ (w : Plane) := ENNReal.ofReal (heatKernel s w * heatKernel s (w - (z - (a - a'))))
  have hψ : Measurable ψ := ENNReal.measurable_ofReal.comp (hk.mul (hk.comp (measurable_id.sub_const _)))
  rw [← resolvent_heatKernel_difference hs]
  have hh := (measurePreserving_sub_right volume a).lintegral_comp_emb
    (Homeomorph.subRight a).measurableEmbedding ψ
  rw [← hh]
  apply lintegral_congr
  intro u
  have hu : u - a - (z - (a - a')) = u - z - a' := by abel
  simp only [ψ, hu, ENNReal.ofReal_mul (resolvent_heatKernel_nonneg hs.le _)]

end KPZ.Removal
