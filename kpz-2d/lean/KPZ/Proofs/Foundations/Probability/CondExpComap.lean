module

public import KPZ.Statements.Foundations.GeneralProbability

/-!
# Conditional expectation under a measurable map

`CondExpComap.Stmt`: `E_μ[g ∘ f | f⁻¹(m)] = E_ν[g | m] ∘ f` almost surely, for `ν = μ.map f`.
Proof: the right side is integrable and measurable for `m.comap f`; every event of `m.comap f` is
`f⁻¹(A)` with `A ∈ m`, and both sides have the integral of `g` over `A` against `ν` there
(`setIntegral_map`); uniqueness of the conditional expectation.
-/

open MeasureTheory

namespace KPZ.Foundations

private theorem condExpComap_aux {Ω Ω' : Type} {_mΩ : MeasurableSpace Ω} {m : MeasurableSpace Ω'}
    {mΩ' : MeasurableSpace Ω'} (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Ω')
    (hf : Measurable f) (g : Ω' → ℝ) (hg : Integrable g (μ.map f)) (hm : m ≤ mΩ') :
    condExp (m.comap f) μ (g ∘ f) =ᵐ[μ] (condExp m (μ.map f) g) ∘ f := by
  have hle : m.comap f ≤ _mΩ := (MeasurableSpace.comap_mono hm).trans hf.comap_le
  have hfm : Measurable[m.comap f, m] f := comap_measurable f
  have hce : Integrable (condExp m (μ.map f) g) (μ.map f) := integrable_condExp
  have hgi : Integrable (g ∘ f) μ :=
    (integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).1 hg
  have hcei : Integrable (condExp m (μ.map f) g ∘ f) μ :=
    (integrable_map_measure hce.aestronglyMeasurable hf.aemeasurable).1 hce
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hgi (fun s _ _ => hcei.integrableOn)
    ?_ ?_).symm
  · rintro s ⟨t, ht, rfl⟩ _
    have ht' : MeasurableSet t := hm _ ht
    have h1 := setIntegral_map ht' hce.aestronglyMeasurable hf.aemeasurable
    have h2 := setIntegral_map ht' hg.aestronglyMeasurable hf.aemeasurable
    simp only [Function.comp_apply] at h1 h2 ⊢
    rw [← h1, ← h2]
    exact setIntegral_condExp hm hg ht
  · exact ((stronglyMeasurable_condExp (m := m)).comp_measurable hfm).aestronglyMeasurable

public theorem condExpComap : CondExpComap.Stmt := by
  intro Ω Ω' _mΩ mΩ' μ _ f hf ν hν g hg m hm
  subst hν
  exact condExpComap_aux μ f hf g hg hm

end KPZ.Foundations
