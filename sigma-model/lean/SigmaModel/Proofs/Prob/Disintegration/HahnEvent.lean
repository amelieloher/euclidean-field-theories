module

public import SigmaModel.Proofs.Bg.Laws.Variation.DensityOverlap
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation

/-! The maximizing event for two equal finite masses, used at P2:L4733. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.ProbDisintegration

/-- The density comparison event attains TV for two measures of equal finite mass. -/
theorem tv_withDensity_eq_hahn {X : Type*} [MeasurableSpace X] (base : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : base.withDensity f univ = base.withDensity g univ)
    (hfinite : base.withDensity f univ ≠ ∞) :
    (base.withDensity f) {x | g x ≤ f x} - (base.withDensity g) {x | g x ≤ f x} =
      Bg.tv (base.withDensity f) (base.withDensity g) := by
  let C := base.withDensity (fun x => min (f x) (g x))
  let R := base.withDensity (fun x => f x - g x)
  let S := base.withDensity (fun x => g x - f x)
  have hR : base.withDensity f = C + R := Bg.DensityOverlap.withDensity_eq_add base hf hg
  have hS : base.withDensity g = C + S := by
    simpa only [min_comm (g _) (f _)] using Bg.DensityOverlap.withDensity_eq_add base hg hf
  have hr : R univ = S univ := Bg.DensityOverlap.residual_mass_eq base hf hg h hfinite
  let A : Set X := {x | g x ≤ f x}
  have hA : MeasurableSet A := measurableSet_le hg hf
  have hzero : S A = 0 :=
    Bg.DensityOverlap.residual_apply_eq_zero base hA fun _ hx => hx
  have hfull : R A = R univ := by
    have hz : R Aᶜ = 0 :=
      Bg.DensityOverlap.residual_apply_eq_zero base hA.compl fun _ hx => le_of_not_ge hx
    simpa [hz] using measure_add_measure_compl (μ := R) hA
  have hc : C A ≠ ∞ := ne_top_of_le_ne_top hfinite
    ((withDensity_mono (ae_of_all base fun x => min_le_left (f x) (g x)) A).trans
      (measure_mono (subset_univ A)))
  have hdiff : (base.withDensity f) A - (base.withDensity g) A = R univ := by
    rw [hR, hS, Measure.add_apply, Measure.add_apply, hzero, hfull, add_zero,
      ENNReal.add_sub_cancel_left hc]
  change (base.withDensity f) A - (base.withDensity g) A = _
  rw [hdiff]
  refine le_antisymm ?_ ?_
  · rw [← hdiff]
    exact tsub_le_iff_left.mpr (Bg.TotalVariation.le_iff_event.mp le_rfl A hA).1
  · refine Bg.TotalVariation.le_iff_event.mpr fun B _ => ?_
    rw [hR, hS, Measure.add_apply, Measure.add_apply, add_assoc, add_assoc]
    exact ⟨add_le_add le_rfl ((measure_mono (subset_univ B)).trans (by simp)),
      add_le_add le_rfl ((measure_mono (subset_univ B)).trans (by rw [← hr]; simp))⟩

end SigmaModel.ProbDisintegration
