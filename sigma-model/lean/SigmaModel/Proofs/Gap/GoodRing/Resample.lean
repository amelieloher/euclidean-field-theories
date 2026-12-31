module

public import SigmaModel.Proofs.Prob.Prescribed.Basic

/-!
# Resampling a block of coordinates of a product probability

General tool for GapBadSide and GapGoodRing (P2:L5982–5999): overwriting the coordinates
in `S` of one sample by those of an independent sample does not change the product law.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapBadSide

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Patching two independent samples of a product probability preserves the law. -/
theorem measurePreserving_probPatch (S : Finset I) :
    MeasurePreserving (fun p : (∀ i, X i) × (∀ i, X i) => probPatch S p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨Prescribed.measurable_patch S, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hpre : (fun p : (∀ i, X i) × (∀ i, X i) => probPatch S p.1 p.2) ⁻¹'
      (Set.univ.pi s) =
      (Set.univ.pi fun i => if i ∈ S then s i else Set.univ) ×ˢ
        (Set.univ.pi fun i => if i ∈ S then Set.univ else s i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, probPatch]
    constructor
    · intro h
      constructor
      · intro i
        by_cases hi : i ∈ S
        · simpa [hi] using h i
        · simp [hi]
      · intro i
        by_cases hi : i ∈ S
        · simp [hi]
        · simpa [hi] using h i
    · intro h i
      by_cases hi : i ∈ S
      · simpa [hi] using h.1 i
      · simpa [hi] using h.2 i
  rw [Measure.map_apply (Prescribed.measurable_patch S) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]

/-- Iterated-integral form of `measurePreserving_probPatch`. -/
theorem lintegral_probPatch (S : Finset I) {F : (∀ i, X i) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂Measure.pi μ =
      ∫⁻ a, ∫⁻ b, F (probPatch S a b) ∂Measure.pi μ ∂Measure.pi μ := by
  have h := measurePreserving_probPatch μ S
  rw [← h.lintegral_comp hF]
  exact lintegral_prod _ (hF.comp h.measurable).aemeasurable

end SigmaModel.GapBadSide
