module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Independence.Basic

/-! # Projected path events and independence in a restriction σ-field -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace KPZ.Foundations

/-- Borel representative in the σ-field of the input of an existential path event
(Section 11.4). If the field is measurable in the restriction σ-field, the representative is also
measurable there. The quantified witness space may include the two path parameters, both paths,
and an extension of the restricted field. The ambient measure is used for the almost-everywhere
equality. -/
def ProjectionMeasurable.Stmt : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω), m ≤ mΩ →
  ∀ (E W : Type) [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    (f : Ω → E), Measurable[m] f →
    ∀ A : Set (E × W), MeasurableSet A →
      ∃ B : Set Ω, MeasurableSet[m] B ∧ (f ⁻¹' (Prod.fst '' A)) =ᵐ[P] B

/-- Independent σ-fields give independent events that have representatives in their respective
σ-fields up to a null set (Section 11.4; Step 3 of the proof of Lemma 11.12). -/
def IndepSetOfAEEq.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ι : Type) (m : ι → MeasurableSpace Ω), iIndep m P →
    ∀ A : ι → Set Ω, (∀ i, ∃ B : Set Ω, MeasurableSet[m i] B ∧ A i =ᵐ[P] B) →
      iIndepSet A P

end KPZ.Foundations
