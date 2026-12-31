module

public import Phi44.Defs.P1b.Dynamics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weak continuum equation on time subintervals

The difference of the two cumulative white-noise tests is square
integrable. Subtract the equations at the endpoints on a common
full-measure event using the continuous tested paths.
-/

open Filter MeasureTheory Set
open scoped Laplacian

namespace Phi44.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution}
  {η ν : ℝ}

/-- The cumulative white-noise test in the weak equation belongs to L². -/
public theorem ou_continuum_time_test_memLp (t : ℝ) (f : SchwartzTestFn) :
    MemLp (timeTestFn t f) 2 continuumNoiseIntensity := by
  let m := (volume : Measure ℝ).restrict (Ici 0)
  let A : ℝ → ℝ := (Icc 0 t).indicator 1
  have hA : Measurable A := measurable_const.indicator measurableSet_Icc
  have hAint : Integrable A m := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const ?_)
    exact ne_top_of_le_ne_top (by simp : (volume : Measure ℝ) (Icc 0 t) ≠ ⊤)
      (Measure.restrict_apply_le _ _)
  have he : ∀ s, A s ^ 2 = A s := by
    intro s
    by_cases hs : s ∈ Icc 0 t <;> simp [A, hs]
  have hi : Integrable (fun y => f y ^ 2) (volume : Measure Space) :=
    (memLp_two_iff_integrable_sq f.continuous.aestronglyMeasurable).mp (f.memLp 2)
  change MemLp (fun z : ℝ × Space => A z.1 * f z.2) 2 (m.prod volume)
  refine (memLp_two_iff_integrable_sq
    ((hA.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable).mpr ?_
  change Integrable (fun z : ℝ × Space => (A z.1 * f z.2) ^ 2) (m.prod volume)
  simpa only [mul_pow, he] using (hAint.mul_prod hi)

/-- Subtracting two fixed-test equations gives the weak equation on a
subinterval with the corresponding white-noise increment. -/
public theorem ou_linear_weak_increment (h : IsLinearSolution η ν ξ D P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : SchwartzTestFn) :
    ∀ᵐ ω ∂P, D b ω f - D a ω f =
      (∫ s in a..b, D s ω ((η * ν) • Δ f)) +
        √(2 * η) * ξ (timeTestFn b f - timeTestFn a f) ω := by
  have hnoise := h.noise.linear (-1) (timeTestFn a f) (timeTestFn b f)
    (ou_continuum_time_test_memLp a f) (ou_continuum_time_test_memLp b f)
  rw [show (-1 : ℝ) • timeTestFn a f + timeTestFn b f = timeTestFn b f - timeTestFn a f by
    simp [sub_eq_add_neg, add_comm]] at hnoise
  filter_upwards [h.integral_eq f a ha, h.integral_eq f b (ha.trans hab), h.continuous, hnoise]
    with ω hwa hwb hwc hwn
  have hI {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable (fun s => D s ω ((η * ν) • Δ f)) volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact (hwc _).mono fun _ hs => hu.trans hs.1
  change ξ (timeTestFn b f - timeTestFn a f) ω =
    -1 * ξ (timeTestFn a f) ω + ξ (timeTestFn b f) ω at hwn
  rw [hwb, hwa, hwn, ← intervalIntegral.integral_add_adjacent_intervals (hI le_rfl ha) (hI ha hab)]
  ring

end Phi44.Proofs
