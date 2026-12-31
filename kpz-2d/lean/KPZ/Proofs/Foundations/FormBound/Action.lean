module

public import KPZ.Defs.Semigroup
import KPZ.Proofs.Foundations.FeynmanKac.Laws
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Composition of kernel actions

The semigroup identity acts on arbitrary nonnegative measurable functions by Tonelli.
Writing it for the action on functions makes it possible to iterate an estimate at
a short time, with extended nonnegative integrals throughout.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.FormBound

private theorem action_comp {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]
    {p g : E → ℝ≥0∞} {q : E → E → ℝ≥0∞} (hp : Measurable p) (hg : Measurable g)
    (hq : Measurable (Function.uncurry q)) :
    (∫⁻ y, (∫⁻ z, p z * q z y ∂μ) * g y ∂μ) =
      ∫⁻ z, p z * (∫⁻ y, q z y * g y ∂μ) ∂μ := by
  calc
    _ = ∫⁻ y, (∫⁻ z, (p z * q z y) * g y ∂μ) ∂μ := by
      refine lintegral_congr fun y => ?_
      have hf : Measurable (fun z => p z * q z y) := hp.mul (hq.comp measurable_prodMk_right)
      exact (lintegral_mul_const _ hf).symm
    _ = ∫⁻ z, (∫⁻ y, p z * (q z y * g y) ∂μ) ∂μ := by
      refine (lintegral_lintegral_swap ?_).trans ?_
      · exact (((hp.comp measurable_snd).mul (hq.comp measurable_swap)).mul
          (hg.comp measurable_fst)).aemeasurable
      · simp_rw [mul_assoc]
    _ = _ := by
      refine lintegral_congr fun z => ?_
      have hf : Measurable (fun y => q z y * g y) := (hq.comp measurable_prodMk_left).mul hg
      exact lintegral_const_mul _ hf

private theorem action_comp_of_eq {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] {p w g : E → ℝ≥0∞} {q : E → E → ℝ≥0∞}
    (hp : Measurable p) (hg : Measurable g) (hq : Measurable (Function.uncurry q))
    (hw : ∀ y, w y = ∫⁻ z, p z * q z y ∂μ) :
    (∫⁻ y, w y * g y ∂μ) = ∫⁻ z, p z * (∫⁻ y, q z y * g y ∂μ) ∂μ := by
  simp_rw [hw]
  exact action_comp μ hp hg hq

private theorem kernel_measurable_at {n : ℕ} {V : (Fin n → Plane) → ℝ} (hV : Measurable V)
    (α : Fin n → Plane) (r : ℝ) : Measurable (Function.uncurry (feynmanKacKernel V α r)) := by
  have hm₀ : Measurable (fun p : (ℝ × (Fin n → Plane)) × ((Fin n → Plane) × (Fin n → Plane)) =>
      feynmanKacKernel V p.1.2 p.1.1 p.2.1 p.2.2) := feynmanKacMeasurability n V hV
  change Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) => feynmanKacKernel V α r p.1 p.2)
  have hmap : Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) => ((r, α), p)) :=
    measurable_prodMk_left
  have hc := hm₀.comp hmap
  simpa only [Function.comp_def] using hc

/-- Composition of two positive-time Feynman–Kac kernel actions. -/
public theorem kernel_action_add {n : ℕ} {V : (Fin n → Plane) → ℝ} (hV : Measurable V)
    {K : ℝ} (hK : ∀ x, |V x| ≤ K) (α : Fin n → Plane)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {g : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) (x : Fin n → Plane) :
    (∫⁻ y : Fin n → Plane, feynmanKacKernel V α (s + t) x y * g y) =
      ∫⁻ z : Fin n → Plane, feynmanKacKernel V α s x z *
        (∫⁻ y : Fin n → Plane, feynmanKacKernel V α t z y * g y) := by
  let p := feynmanKacKernel V α s x
  let q := feynmanKacKernel V α t
  let w := feynmanKacKernel V α (s + t) x
  change (∫⁻ y : Fin n → Plane, w y * g y) = ∫⁻ z : Fin n → Plane, p z * (∫⁻ y, q z y * g y)
  have hp : Measurable p := by
    have hm : Measurable (fun z : (Fin n → Plane) × (Fin n → Plane) =>
        feynmanKacKernel V α s z.1 z.2) := kernel_measurable_at hV α s
    have hx : Measurable (fun y : Fin n → Plane => (x, y)) := measurable_prodMk_left
    have hh := hm.comp hx
    simpa only [Function.comp_def, p] using hh
  have hq : Measurable (Function.uncurry q) := kernel_measurable_at hV α t
  have hw (y : Fin n → Plane) : w y = ∫⁻ z : Fin n → Plane, p z * q z y :=
    (feynmanKacKernelLaws n V hV K hK α s t hs ht x y).2
  exact @action_comp_of_eq (Fin n → Plane) _ volume _ p w g q hp hg hq hw

end KPZ.Foundations.FormBound
