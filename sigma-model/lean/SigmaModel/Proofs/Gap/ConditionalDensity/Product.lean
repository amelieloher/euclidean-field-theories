module

public import SigmaModel.Proofs.Prob.Prescribed.Basic

/-!
Two identities for finite products of probability measures, used for GapConditionalDensity
(P2:L5778): resampling a set of coordinates preserves the product, and a finite marginal of a
product is the product over that set.
-/

public section

open MeasureTheory

namespace SigmaModel.GapConditionalDensity

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Taking the coordinates in `s` from one independent sample and the others from a second
one again gives the product law. -/
theorem map_prod_probPatch (s : Finset I) :
    ((Measure.pi μ).prod (Measure.pi μ)).map (fun p => probPatch s p.1 p.2) = Measure.pi μ := by
  refine (Measure.pi_eq fun A hA => ?_).symm
  rw [Measure.map_apply (Prescribed.measurable_patch s) (MeasurableSet.univ_pi hA)]
  have h : (fun p : (∀ i, X i) × (∀ i, X i) => probPatch s p.1 p.2) ⁻¹' Set.univ.pi A =
      (Set.univ.pi fun i => if i ∈ s then A i else Set.univ) ×ˢ
        (Set.univ.pi fun i => if i ∈ s then Set.univ else A i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, probPatch]
    constructor
    · intro h
      constructor <;> intro i <;> have := h i <;> split_ifs at this ⊢ <;> trivial
    · rintro ⟨h₁, h₂⟩ i
      have a := h₁ i
      have b := h₂ i
      split_ifs at a b ⊢ <;> assumption
  rw [h, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The marginal of a finite product of probability measures on a finite set of coordinates. -/
theorem map_pi_restrict (s : Finset I) :
    (Measure.pi μ).map (fun q (i : s) => q i) = Measure.pi (fun i : s => μ i) := by
  refine (Measure.pi_eq fun A hA => ?_).symm
  have hm : Measurable (fun (q : ∀ i, X i) (i : s) => q i) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA)]
  let B : ∀ i, Set (X i) := fun i => if h : i ∈ s then A ⟨i, h⟩ else Set.univ
  have h : (fun (q : ∀ i, X i) (i : s) => q i) ⁻¹' Set.univ.pi A = Set.univ.pi B := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, B]
    constructor
    · intro h i
      split_ifs with hi
      · exact h ⟨i, hi⟩
      · trivial
    · intro h i
      simpa [i.2] using h i.1
  rw [h, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ s)
    (fun i _ hi => by simp [B, hi]), ← Finset.prod_coe_sort s]
  exact Finset.prod_congr rfl fun i _ => by simp [B, i.2]

end SigmaModel.GapConditionalDensity
