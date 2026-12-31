module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
import Phi44Eps.Proofs.Foundations.LinearProcess.Extension

/-!
# A consistent linear family of laws comes from a process

Paper `paper/phi44eps.tex`, line 3839. The laws of `(Φ(f))_{f ∈ J}`, `J ⊂ C_c(ℝ³)` finite, form a projective family, because restrictions and permutations of the
coordinates are linear maps. Kolmogorov's extension theorem on `ℝ^{C_c(ℝ³)}` gives the process as the family of coordinates. The bound of the second moments is not needed.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Phi44Eps.Proofs

namespace LinearProcess

/-- The functions `f ∈ C_c(ℝ³)`. -/
private abbrev CcFun : Type := {f : Space → ℝ // IsCc f}

/-- The law of `(Φ(f))_{f ∈ J}`. -/
private noncomputable def finsetLaw (ν : (k : ℕ) → (Fin k → Space → ℝ) → Measure (Fin k → ℝ)) (J : Finset CcFun) : Measure (J → ℝ) :=
  (ν J.card fun i => (J.equivFin.symm i).1.1).map fun y j => y (J.equivFin j)

private theorem measurable_reindex {X Y : Type*} (e : X → Y) : Measurable fun (y : Y → ℝ) x => y (e x) :=
  Measurable.of_eval fun x => measurable_pi_apply (e x)

/-- The law of a finite sequence of functions in `J`, with repetitions, is the image of the law of `J`. -/
private theorem map_finsetLaw {ν : (k : ℕ) → (Fin k → Space → ℝ) → Measure (Fin k → ℝ)} (hν : IsLinearFamilyOfLaws ν) (J : Finset CcFun) {l : ℕ} (g : Fin l → J) :
    (finsetLaw ν J).map (fun y i => y (g i)) = ν l fun i => (g i).1.1 := by
  have h := hν.linear J.card l (Matrix.of fun i j => if j = J.equivFin (g i) then 1 else 0) (fun i => (J.equivFin.symm i).1.1) fun i => (J.equivFin.symm i).1.2
  rw [finsetLaw, Measure.map_map (measurable_reindex g) (measurable_reindex _)]
  convert h.symm using 2
  · funext y i
    simp [Matrix.mulVec, dotProduct]
  · funext i x
    simp

private theorem isProjective_finsetLaw {ν : (k : ℕ) → (Fin k → Space → ℝ) → Measure (Fin k → ℝ)} (hν : IsLinearFamilyOfLaws ν) :
    IsProjectiveMeasureFamily (α := fun _ : CcFun => ℝ) (finsetLaw ν) := by
  intro I J hJI
  rw [finsetLaw, ← map_finsetLaw hν I fun i => ⟨(J.equivFin.symm i).1, hJI (J.equivFin.symm i).2⟩, Measure.map_map (measurable_reindex _) (measurable_reindex _)]
  congr 1
  funext y j
  simp [Finset.restrict₂]

end LinearProcess

open LinearProcess in
/-- **A process with given laws** (line 3839). -/
theorem linearProcessExists : Phi44Eps.LinearProcessExists.Stmt := by
  classical
  intro ν hν
  have hprob : ∀ J, IsProbabilityMeasure (finsetLaw ν J) := fun J =>
    have := hν.isProbabilityMeasure J.card (fun i => (J.equivFin.symm i).1.1) fun i => (J.equivFin.symm i).1.2
    (Measure.isProbabilityMeasure_map_iff (measurable_reindex _).aemeasurable).2 this
  obtain ⟨P, hP⟩ := exists_isProjectiveLimit (finsetLaw ν) (isProjective_finsetLaw hν)
  refine ⟨CcFun → ℝ, inferInstance, P, fun f ω => if h : IsCc f then ω ⟨f, h⟩ else 0, hP.isProbabilityMeasure, fun f hf => ?_, fun k f hf => ?_⟩
  · simpa only [dite_eq_left hf] using measurable_pi_apply (⟨f, hf⟩ : CcFun)
  · let J : Finset CcFun := Finset.univ.image fun i => ⟨f i, hf i⟩
    let g : Fin k → J := fun i => ⟨⟨f i, hf i⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have h := map_finsetLaw hν J g
    rw [← hP J, Measure.map_map (measurable_reindex g) (Finset.measurable_restrict J)] at h
    rw [← h]
    congr 1
    funext ω i
    simp [g, hf i]

end Phi44Eps.Proofs
