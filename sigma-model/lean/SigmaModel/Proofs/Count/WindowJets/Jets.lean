module

public import SigmaModel.Statements.Count.Continuity
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# CountContinuityWindowJets (L7073–L7078)

The determinant and adjugate are smooth polynomials in the entries.
-/

public section

open scoped Matrix.Norms.Elementwise

namespace SigmaModel

private theorem windowDetSmooth {ι : Type} [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix ι ι ℝ => A.det) := by
  simp only [Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  apply ContDiff.const_smul
  apply contDiff_prod
  intro i _
  exact contDiff_apply_apply ℝ ℝ (σ i) i

private theorem windowAdjugateSmooth {ι : Type} [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix ι ι ℝ => A.adjugate) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [Matrix.adjugate_apply]
  apply windowDetSmooth.comp
  apply contDiff_pi.mpr
  intro k
  apply contDiff_pi.mpr
  intro l
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]
    exact contDiff_const
  · simp only [h, ite_false]
    exact contDiff_apply_apply ℝ ℝ k l

theorem CountContinuityWindowJets.proof : CountContinuityWindowJets.Stmt := by
  intro ι _ _
  dsimp only
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun A : Matrix ι ι ℝ => A.det)
      {A | 0 < A.det} := windowDetSmooth.contDiffOn
  have hn : ∀ A : Matrix ι ι ℝ, A ∈ {A | 0 < A.det} → A.det ≠ 0 :=
    fun _ h => ne_of_gt h
  refine ⟨?_, hd.log hn⟩
  refine ((hd.inv hn).smul windowAdjugateSmooth.contDiffOn).congr ?_
  intro A _
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

end SigmaModel
