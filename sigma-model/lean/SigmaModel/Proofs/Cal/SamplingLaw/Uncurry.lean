module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Uncurrying preserves finite product measures

A general lemma, used for CalSamplingLaw (P2:L4586–4592): a product over `I` of products over
`J` is the product over `I × J`.
-/

public section

open MeasureTheory

namespace SigmaModel.CalSamplingLaw

/-- Flat and nested indices give the same product measure. -/
theorem uncurry_preserving {I J : Type*} [Fintype I] [Fintype J] {X : I → J → Type*}
    [∀ i j, MeasurableSpace (X i j)] (μ : ∀ i j, Measure (X i j))
    [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (fun (u : ∀ i j, X i j) (p : I × J) => u p.1 p.2)
      (Measure.pi fun i => Measure.pi fun j => μ i j)
      (Measure.pi fun p : I × J => μ p.1 p.2) := by
  have m : Measurable fun (u : ∀ i j, X i j) (p : I × J) => u p.1 p.2 :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  have pre : (fun (u : ∀ i j, X i j) (p : I × J) => u p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs), pre, Measure.pi_pi,
    Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

end SigmaModel.CalSamplingLaw
