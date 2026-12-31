module

public import Phi44.Proofs.P1.DynExist.ProdNoise

/-!
# Slices of the product space

A property that holds a.e. on `Ω × U` holds, for a.e. `u`, a.e. on `Ω`; an a.e. measurable function of the first coordinate is
a.e. measurable on `Ω`; laws of functions of the first coordinate.
-/

@[expose] public section

open MeasureTheory

namespace Phi44.Proofs.DynExist

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] {P : Measure Ω} {ρ : Measure U}

theorem ae_slice [SFinite P] [SFinite ρ] {p : Ω × U → Prop} (h : ∀ᵐ q ∂(P.prod ρ), p q) :
    ∀ᵐ u ∂ρ, ∀ᵐ ω ∂P, p (ω, u) := by
  have h1 : ∀ᵐ z ∂(ρ.prod P), p z.swap :=
    (Measure.measurePreserving_swap (μ := ρ) (ν := P)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h1

theorem aemeasurable_of_comp_fst [SFinite P] [IsProbabilityMeasure ρ] {β : Type*} [MeasurableSpace β]
    {f : Ω → β} (h : AEMeasurable (fun q : Ω × U => f q.1) (P.prod ρ)) : AEMeasurable f P := by
  have h1 : ∀ᵐ q ∂(P.prod ρ), f q.1 = h.mk _ q := h.ae_eq_mk
  obtain ⟨u, hu⟩ := (ae_slice h1).exists
  exact ⟨fun ω => h.mk _ (ω, u), h.measurable_mk.comp measurable_prodMk_right, hu⟩

theorem map_eq_prod_map_comp_fst [SFinite P] [IsProbabilityMeasure ρ] {β : Type*} [MeasurableSpace β]
    {G : Ω → β} (h : AEMeasurable G P) : (P.prod ρ).map (fun q : Ω × U => G q.1) = P.map G := by
  have h1 : (P.prod ρ).map Prod.fst = P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h2 := AEMeasurable.map_map_of_aemeasurable (μ := P.prod ρ) (f := Prod.fst) (g := G)
    (by rw [h1]; exact h) measurable_fst.aemeasurable
  rw [Function.comp_def] at h2
  rw [← h2, h1]

end Phi44.Proofs.DynExist
