module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Time

/-!
# Time differentiation of the maximiser

The smoothing-time derivative in (2.6), tested against a bounded function, is its covariance
with `|y - x|²` under `m_s^x(h)`, divided by `2s²`.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace KPZ.HelfferSjostrand.Source

open Foundations.HeightHeat

/-- The positive-time derivative of the maximiser tested against a bounded function. -/
public theorem maximiser_time_covariance {s : ℝ} (hs : 0 < s) {h : Height}
    {B C : ℝ} (hh : ∀ y, h y ≤ B) {a : Plane → ℝ} (ha : Measurable a)
    (hC : ∀ y, |a y| ≤ C) (x : Plane) :
    let m := maximiser s h x
    HasDerivAt (fun r => ∫ y, a y ∂maximiser r h x)
      (((∫ y, (‖y - x‖ ^ 2 * a y) ∂m) -
        (∫ y, a y ∂m) * (∫ y, ‖y - x‖ ^ 2 ∂m)) / (2 * s ^ 2)) s := by
  let E (y : Plane) := Real.exp (h y)
  let A (y : Plane) := a y * E y
  let W (y : Plane) := ‖y - x‖ ^ 2
  let Z (r : ℝ) := heatAverage r E x
  let N (r : ℝ) := heatAverage r A x
  have hm := h.continuous.measurable
  have hE : Measurable E := hm.exp
  have hEB (y : Plane) : |E y| ≤ Real.exp B := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hh y)
  have hA (y : Plane) : |A y| ≤ C * Real.exp B := by
    unfold A
    rw [abs_mul]
    exact mul_le_mul (hC y) (hEB y) (abs_nonneg _) ((abs_nonneg _).trans (hC y))
  have hp (r : ℝ) (hr : 0 < r) : 0 < Z r := average_pos hr hm hh x
  have he (r : ℝ) (hr : 0 < r) (f : Plane → ℝ) :
      (∫ y, f y ∂maximiser r h x) =
        heatAverage r (fun y => f y * E y) x / Z r :=
    maximiser_integral_eq hr hm x (hp r hr) f
  have hn := heatAverage_time_deriv hs (ha.mul hE) hA x
  have hz := heatAverage_time_deriv hs hE hEB x
  change HasDerivAt N (heatAverage s (fun y => W y * A y) x / (2 * s ^ 2) - N s / s) s at hn
  change HasDerivAt Z (heatAverage s (fun y => W y * E y) x / (2 * s ^ 2) - Z s / s) s at hz
  dsimp only
  apply ((hn.div hz (hp s hs).ne').congr_of_eventuallyEq ?_).congr_deriv
  · rw [he s hs (fun y => W y * a y), he s hs a, he s hs W]
    simp only [mul_assoc, A]
    have hn' : heatAverage s (fun y => a y * E y) x = N s := rfl
    rw [hn']
    change _ = _
    field_simp [(hp s hs).ne', hs.ne']
    ring
  · filter_upwards [Ioi_mem_nhds hs] with r hr
    exact he r hr a

end KPZ.HelfferSjostrand.Source
