module

public import SigmaModel.Proofs.Bg.Laws.Tower.Density

/-! # Weighted transport on a restricted source (P2:L1957–1963)

A bound on the area pushforward and a pointwise weight comparison give a bound
on the weighted pushforward.
-/

public section

namespace SigmaModel.HistoryPrefixPaths

open MeasureTheory
open scoped ENNReal

theorem map_restrict_withDensity_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {T : α → β} {S : Set α}
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} {a k : ℝ≥0∞}
    (hT : Measurable T) (hS : MeasurableSet S) (hg : Measurable g)
    (harea : μ.map T ≤ k • ν) (hweight : ∀ᵐ x ∂μ.restrict S, f x ≤ a * g (T x)) :
    ((μ.withDensity f).restrict S).map T ≤ (a * k) • ν.withDensity g := by
  rw [restrict_withDensity hS]
  have hgT := hg.comp hT
  have hw := withDensity_mono hweight
  refine (Measure.map_mono hw hT).trans ?_
  change ((μ.restrict S).withDensity (a • (g ∘ T))).map T ≤ _
  rw [withDensity_smul a hgT, Measure.map_smul _ hT.aemeasurable,
    Bg.LawTower.map_withDensity_comp ⟨hT, rfl⟩ hg, ← smul_smul,
    ← withDensity_smul_measure k]
  have hν : ((μ.restrict S).map T).withDensity g ≤ (k • ν).withDensity g := by
    refine Measure.le_iff.2 fun V hV => ?_
    simp only [withDensity_apply _ hV]
    exact lintegral_mono' (Measure.restrict_mono Set.Subset.rfl
      ((Measure.map_mono Measure.restrict_le_self hT).trans harea)) le_rfl
  refine Measure.le_iff'.2 fun V => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr

/-- A common bound on all sections also bounds the product pushforward. -/
theorem map_restrict_prod_le {α Ω β : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure α} {ρ : Measure Ω} [SFinite μ] [IsProbabilityMeasure ρ]
    {ν : Measure β} {S : Set (α × Ω)} {T : α × Ω → β}
    (hS : MeasurableSet S) (hT : Measurable T)
    (h : ∀ᵐ z ∂ρ, ((μ.restrict {x | (x, z) ∈ S}).map (fun x => T (x, z))) ≤ ν) :
    ((μ.prod ρ).restrict S).map T ≤ ν := by
  refine Measure.le_iff.2 fun V hV => ?_
  rw [Measure.map_apply hT hV, Measure.restrict_apply (hT hV),
    Measure.prod_apply_symm ((hT hV).inter hS)]
  have hsection (z : Ω) : Measurable (fun x : α => (x, z)) :=
    measurable_id.prodMk measurable_const
  calc
    _ ≤ ∫⁻ _ : Ω, ν V ∂ρ := by
      apply lintegral_mono_ae
      filter_upwards [h] with z hz
      have hv := Measure.le_iff.1 hz V hV
      have hm : Measurable (fun x => T (x, z)) := hT.comp (hsection z)
      rw [Measure.map_apply hm hV, Measure.restrict_apply (hm hV)] at hv
      exact hv
    _ = ν V := by simp

end SigmaModel.HistoryPrefixPaths

