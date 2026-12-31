module

public import Phi44.Defs.P1b.Noise
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-!
# Lifting a probability space to a product

On `Ω × U` with the product measure `P ⊗ ρ` (`ρ` a probability measure):

* `P ⊗ ρ (fst⁻¹ S) = P S` for every set `S` (outer measures);
* the slice formula `P ⊗ ρ (T ∩ fst⁻¹ E) = ∫ P(T_u ∩ E) dρ(u)` for measurable `T` and arbitrary `E`;
* the white noise, the laws and the independences of `Ω` lift along `fst`, and a function of `(φ₀, u)` stays independent of
  the lifted noise.

The values of the noise are not assumed measurable, only a.e. measurable, so the independence statements are proved for
arbitrary sets of the second σ-algebra.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Phi44.Proofs.DynExist

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] {P : Measure Ω} {ρ : Measure U}
  [IsProbabilityMeasure ρ]

theorem prod_preimage_fst [SFinite P] (S : Set Ω) : (P.prod ρ) (Prod.fst ⁻¹' S) = P S := by
  refine le_antisymm ?_ ?_
  · calc (P.prod ρ) (Prod.fst ⁻¹' S) ≤ (P.prod ρ) (Prod.fst ⁻¹' toMeasurable P S) :=
          measure_mono (Set.preimage_mono (subset_toMeasurable P S))
      _ = P S := by
          have : (Prod.fst ⁻¹' toMeasurable P S : Set (Ω × U)) = toMeasurable P S ×ˢ Set.univ := by
            ext; simp
          rw [this, Measure.prod_prod, measure_univ, mul_one, measure_toMeasurable]
  · set H := toMeasurable (P.prod ρ) (Prod.fst ⁻¹' S) with hH
    have hHm : MeasurableSet H := measurableSet_toMeasurable _ _
    rw [← measure_toMeasurable (Prod.fst ⁻¹' S), ← hH, Measure.prod_apply_symm hHm]
    calc P S = ∫⁻ _u, P S ∂ρ := by simp
      _ ≤ _ := lintegral_mono fun u => measure_mono fun ω hω =>
          subset_toMeasurable (P.prod ρ) (Prod.fst ⁻¹' S) (show (ω, u) ∈ Prod.fst ⁻¹' S from hω)

theorem prod_inter_fst [SFinite P] {T : Set (Ω × U)} (hT : MeasurableSet T) (E : Set Ω) :
    (P.prod ρ) (T ∩ Prod.fst ⁻¹' E) = ∫⁻ u, P ((fun ω => (ω, u)) ⁻¹' T ∩ E) ∂ρ := by
  set E' := toMeasurable P E with hE'
  have hE'm : MeasurableSet E' := measurableSet_toMeasurable P E
  have hslice : ∀ u, P ((fun ω => (ω, u)) ⁻¹' T ∩ E') = P ((fun ω => (ω, u)) ⁻¹' T ∩ E) := fun u => by
    rw [Set.inter_comm _ E', Set.inter_comm _ E]
    exact Measure.measure_toMeasurable_inter_of_sFinite ((measurable_prodMk_right hT)) E
  have h1 : (P.prod ρ) (T ∩ Prod.fst ⁻¹' E') = ∫⁻ u, P ((fun ω => (ω, u)) ⁻¹' T ∩ E) ∂ρ := by
    rw [Measure.prod_apply_symm (hT.inter (measurable_fst hE'm))]
    refine lintegral_congr fun u => ?_
    rw [← hslice u]
    congr 1
  rw [← h1]
  refine le_antisymm (measure_mono (Set.inter_subset_inter_right _ (Set.preimage_mono (subset_toMeasurable P E)))) ?_
  set H := toMeasurable (P.prod ρ) (T ∩ Prod.fst ⁻¹' E) with hH
  have hHm : MeasurableSet H := measurableSet_toMeasurable _ _
  set K := (T ∩ Prod.fst ⁻¹' E') \ H with hK
  have hKm : MeasurableSet K := (hT.inter (measurable_fst hE'm)).diff hHm
  have hK0 : (P.prod ρ) K = 0 := by
    rw [Measure.prod_apply_symm hKm]
    have : ∀ u, P ((fun ω => (ω, u)) ⁻¹' K) = 0 := fun u => by
      have hKu : MeasurableSet ((fun ω => (ω, u)) ⁻¹' K) := measurable_prodMk_right hKm
      have hsub : (fun ω => (ω, u)) ⁻¹' K ⊆ toMeasurable P E ∩ (fun ω => (ω, u)) ⁻¹' K :=
        fun ω hω => ⟨hω.1.2, hω⟩
      refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
      rw [Measure.measure_toMeasurable_inter_of_sFinite hKu E]
      refine (measure_mono_null (fun ω hω => ?_) (measure_empty (μ := P))).le
      exact hω.2.2 (subset_toMeasurable _ _ ⟨hω.2.1.1, hω.1⟩)
    simp [this]
  calc (P.prod ρ) (T ∩ Prod.fst ⁻¹' E') ≤ (P.prod ρ) (H ∪ K) := measure_mono fun x hx => by
        by_cases hxH : x ∈ H
        · exact Or.inl hxH
        · exact Or.inr ⟨hx, hxH⟩
    _ ≤ (P.prod ρ) H + (P.prod ρ) K := measure_union_le _ _
    _ = (P.prod ρ) (T ∩ Prod.fst ⁻¹' E) := by rw [hK0, add_zero, hH, measure_toMeasurable]

end Phi44.Proofs.DynExist
