module

public import SigmaModel.Statements.Bg.Laws.TotalVariation

/-!
# Total variation of probability laws

L303 fixes the convention. Measurable maps and products give the comparison of
marginals used at L7295–L7308 and L7320–L7342.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg
namespace TotalVariation

private theorem event_diff_le {a b c : ℝ≥0∞} :
    (a - b) + (b - a) ≤ c ↔ a ≤ b + c ∧ b ≤ a + c := by
  simp only [add_comm _ c, ← tsub_le_iff_right]
  rcases le_total a b with h | h
  · simp [tsub_eq_zero_of_le h]
  · simp [tsub_eq_zero_of_le h]

/-- An event bound in both directions is equivalent to a TV bound. -/
theorem le_iff_event {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {c : ℝ≥0∞} :
    tv μ ν ≤ c ↔ ∀ A, MeasurableSet A → μ A ≤ ν A + c ∧ ν A ≤ μ A + c := by
  simp only [tv, iSup_le_iff, event_diff_le]

theorem self {X : Type*} [MeasurableSpace X] (μ : Measure X) : tv μ μ = 0 :=
  le_antisymm (le_iff_event.mpr fun _ _ => by simp) bot_le

theorem symm {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : tv μ ν = tv ν μ := by
  unfold tv
  simp only [add_comm]

theorem triangle {X : Type*} [MeasurableSpace X] (μ ν ξ : Measure X) :
    tv μ ξ ≤ tv μ ν + tv ν ξ := by
  refine le_iff_event.mpr fun A hA => ?_
  have h₁ := le_iff_event.mp (le_refl (tv μ ν)) A hA
  have h₂ := le_iff_event.mp (le_refl (tv ν ξ)) A hA
  constructor
  · exact (h₁.1.trans (add_le_add h₂.1 le_rfl)).trans_eq (by ac_rfl)
  · simpa [add_assoc] using h₂.2.trans (add_le_add h₁.2 le_rfl)

theorem map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) {f : X → Y} (hf : Measurable f) :
    tv (μ.map f) (ν.map f) ≤ tv μ ν := by
  refine le_iff_event.mpr fun A hA => ?_
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
  exact le_iff_event.mp le_rfl _ (hf hA)

private theorem lintegral_le_add_of_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f g : X → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ x, f x ≤ g x + c) : (∫⁻ x, f x ∂μ) ≤ (∫⁻ x, g x ∂μ) + c := by
  calc
    (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, g x + c ∂μ := lintegral_mono h
    _ = _ := by rw [lintegral_add_right g measurable_const]; simp

theorem prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (μ' ν' : Measure Y) [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    tv (μ.prod μ') (ν.prod ν') ≤ tv μ ν + tv μ' ν' := by
  refine (triangle _ (ν.prod μ') _).trans (add_le_add ?_ ?_)
  · refine le_iff_event.mpr fun A hA => ?_
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    exact ⟨lintegral_le_add_of_le μ' fun y =>
        (le_iff_event.mp le_rfl _ (measurable_prodMk_right (y := y) hA)).1,
      lintegral_le_add_of_le μ' fun y =>
        (le_iff_event.mp le_rfl _ (measurable_prodMk_right (y := y) hA)).2⟩
  · refine le_iff_event.mpr fun A hA => ?_
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    exact ⟨lintegral_le_add_of_le ν fun x =>
        (le_iff_event.mp le_rfl _ (measurable_prodMk_left (x := x) hA)).1,
      lintegral_le_add_of_le ν fun x =>
        (le_iff_event.mp le_rfl _ (measurable_prodMk_left (x := x) hA)).2⟩

end TotalVariation

open TotalVariation in
theorem TotalVariation.proof : TotalVariation.Stmt := by
  intro X Y _ _ μ ν ξ μ' ν'
  refine ⟨le_iff_event.mpr (fun A _ => ?_), ?_, symm _ _, triangle _ _ _, ?_, prod _ _ _ _⟩
  · exact ⟨(prob_le_one (μ := (μ : Measure X))).trans (by simp),
      (prob_le_one (μ := (ν : Measure X))).trans (by simp)⟩
  · constructor
    · intro h
      apply ProbabilityMeasure.toMeasure_injective
      refine Measure.ext fun A hA => ?_
      have hA' := le_iff_event.mp h.le A hA
      simpa using le_antisymm (by simpa using hA'.1) (by simpa using hA'.2)
    · rintro rfl
      exact self _
  · intro f hf
    simpa only [ProbabilityMeasure.toMeasure_map] using map (μ : Measure X) (ν : Measure X) hf

end SigmaModel.Bg
