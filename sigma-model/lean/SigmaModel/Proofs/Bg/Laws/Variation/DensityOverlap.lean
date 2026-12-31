module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Overlap and residual measures

The overlap of two densities supports `TotalVariationDensity` at L7297–L7304
and `MaximalCoupling` at L3836–L3842.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.Bg.DensityOverlap

theorem withDensity_eq_add {X : Type*} [MeasurableSpace X] (base : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    base.withDensity f =
      base.withDensity (fun x => min (f x) (g x)) + base.withDensity (fun x => f x - g x) := by
  rw [← withDensity_add_left (hf.min hg)]
  congr 1
  funext x
  change f x = min (f x) (g x) + (f x - g x)
  rcases le_total (f x) (g x) with h | h
  · simp [min_eq_left h, tsub_eq_zero_of_le h]
  · rw [min_eq_right h, add_comm, tsub_add_cancel_of_le h]

theorem residual_apply_eq_zero {X : Type*} [MeasurableSpace X] (base : Measure X)
    {f g : X → ℝ≥0∞} {A : Set X} (hA : MeasurableSet A) (h : ∀ x ∈ A, f x ≤ g x) :
    base.withDensity (fun x => f x - g x) A = 0 := by
  rw [withDensity_apply _ hA]
  exact setLIntegral_eq_zero hA fun x hx => tsub_eq_zero_of_le (h x hx)

/-- The residuals of equal finite masses have equal mass. -/
theorem residual_mass_eq {X : Type*} [MeasurableSpace X] (base : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : base.withDensity f univ = base.withDensity g univ)
    (hfinite : base.withDensity f univ ≠ ∞) :
    base.withDensity (fun x => f x - g x) univ =
      base.withDensity (fun x => g x - f x) univ := by
  have hcommon : base.withDensity (fun x => min (f x) (g x)) univ ≠ ∞ :=
    ne_top_of_le_ne_top hfinite
      (withDensity_mono (ae_of_all base fun x => min_le_left (f x) (g x)) univ)
  conv at h =>
    lhs
    rw [withDensity_eq_add base hf hg, Measure.add_apply]
  conv at h =>
    rhs
    rw [withDensity_eq_add base hg hf, Measure.add_apply]
  simp_rw [min_comm (g _) (f _)] at h
  exact (ENNReal.add_right_inj hcommon).mp h

end SigmaModel.Bg.DensityOverlap
