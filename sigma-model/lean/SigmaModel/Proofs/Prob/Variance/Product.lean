module

public import SigmaModel.Proofs.Prob.Variance.EfronStein
public import SigmaModel.Proofs.Prob.Variance.Residual

/-! Efron–Stein on finite dependent products, P2:L6143–6146. -/

public section

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace SigmaModel

private theorem offSite_eq_iSup {I : Type*} (X : I → Type*) [∀ i, MeasurableSpace (X i)]
    (i : I) :
    probOffSite X i = ⨆ j ≠ i, (inferInstance : MeasurableSpace (X j)).comap
      (fun x : ∀ k, X k => x j) := by
  simp only [probOffSite, MeasurableSpace.pi, comap_iSup, comap_comp]
  apply le_antisymm
  · refine iSup_le fun j => ?_
    exact le_iSup_of_le j.1 (le_iSup_of_le j.2 le_rfl)
  · refine iSup_le fun j => iSup_le fun hj => ?_
    exact le_iSup_of_le ⟨j, hj⟩ le_rfl

theorem ProbProductVariance.proof : ProbProductVariance.Stmt := by
  intro I _ X _ μ _ f hf
  let G : I → MeasurableSpace (∀ j, X j) := fun j =>
    (inferInstance : MeasurableSpace (X j)).comap (fun x : ∀ k, X k => x j)
  have hG (j : I) : G j ≤ (inferInstance : MeasurableSpace (∀ k, X k)) :=
    measurable_iff_comap_le.mp (measurable_pi_apply j)
  have hInd : iIndep G (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hXm : AEStronglyMeasurable[⨆ i, G i] f (Measure.pi μ) :=
    hf.aestronglyMeasurable
  refine (ProbVariance.efron_stein (Measure.pi μ) f hf G hG hInd hXm).trans ?_
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [ProbVariance.integral_condVar_eq_residual _ (ProbVariance.offSite_le X i)
    (Measure.pi μ), offSite_eq_iSup X]

end SigmaModel
