module

public import SigmaModel.Proofs.Prob.Prescribed.Basic

/-! Proof of ProbPrescribedSupport, P2:L5778, L5933. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem ProbPrescribedSupport.proof : ProbPrescribedSupport.Stmt := by
  intro I _ _ X _ _ μ _ w lo hi hlo hhi _hw hb s x y
  constructor
  · intro h
    unfold probPrescribedLaw
    rw [Prescribed.patch_eq_of_agree s h]
  · let A : Set (∀ i, X i) := {z | ∀ i ∈ s, z i = x i}
    have hA : MeasurableSet A := by
      have he : A = ⋂ i ∈ s, (fun z : ∀ i, X i => z i) ⁻¹' {x i} := by
        ext z
        simp [A]
      rw [he]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun (_ : i ∈ s) =>
        (measurable_pi_apply i) (measurableSet_singleton _)
    have hp : probPatch s x ⁻¹' A = Set.univ := by
      ext z
      simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro i hi
      simp [probPatch, hi]
    have hm := Prescribed.weight_mass μ w lo hi hlo hhi hb s x
    have := isProbabilityMeasure_normalize hm.1 hm.2
    rw [probPrescribedLaw, Measure.map_apply (Prescribed.measurable_patch_right s x) hA,
      hp, measure_univ]

end SigmaModel
