module

public import SigmaModel.Defs.Spins

/-! Finite products of normalized restrictions for ProbRestrictedRotation (P2:L6219–6223). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ProbRotation

/-- Normalizing each restricted coordinate scales the restricted product measure
by the product of the reciprocal restriction masses. -/
theorem pi_normalize_restrict {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (B : ∀ i, Set (X i)) :
    Measure.pi (fun i => normalize ((μ i).restrict (B i))) =
      (∏ i, (μ i (B i))⁻¹) • (Measure.pi μ).restrict (Set.univ.pi B) := by
  classical
  refine Measure.pi_eq fun t ht => ?_
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi ht),
    ← Set.pi_inter_distrib, Measure.pi_pi, smul_eq_mul]
  simp only [normalize, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (ht _),
    Measure.restrict_apply_univ, Finset.prod_mul_distrib]

end SigmaModel.ProbRotation
