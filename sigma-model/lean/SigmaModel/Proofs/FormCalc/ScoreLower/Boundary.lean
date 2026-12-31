module

public import SigmaModel.Statements.FormCalc.Score
import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
import SigmaModel.Proofs.Screen.Interior.Labels

/-!
# Boundary score for FormCalc.ScoreLower

The score of a constant rotation has derivatives only at sites carrying an exterior field
(L5430, L5762–L5764).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.ScoreLower

open Bg.FiniteGap

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

private noncomputable def boundaryLinear (β : ℝ) (g : ι → Amb n)
    (A : Matrix (Fin n) (Fin n) ℝ) : (ι → Amb n) →L[ℝ] ℝ :=
  (-β) • ∑ x, (innerSL ℝ (g x)).comp
    ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp (ContinuousLinearMap.proj x))

private theorem boundaryLinear_eq (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : ι → Amb n) :
    boundaryLinear β g A u = rotScore β c g (fun _ => (1 : ℝ)) A u := by
  simp [boundaryLinear, rotScore, real_inner_comm]

private theorem boundaryLinear_frame (β : ℝ) (g : ι → Amb n)
    (A : Matrix (Fin n) (Fin n) ℝ) (q : Config ι n) (I : Idx ι n 1)
    (hg : g (I 0).1 = 0) : boundaryLinear β g A (frame q (I 0)) = 0 := by
  classical
  unfold boundaryLinear
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply]
  rw [Finset.sum_eq_zero]
  · simp
  · intro x _
    by_cases hx : x = (I 0).1
    · subst x
      rw [hg, inner_zero_left]
    · simp [frame, ambFrame, Pi.single_eq_of_ne hx]

private theorem scalarTest_ext_weighted (F : (ι → Amb n) →L[ℝ] ℝ)
    (w : ι → ℝ) (q : Config ι n) (I : Idx ι n 1) :
    (scalarTest F F.contDiff).ext w q I = w (I 0).1 * F (frame q (I 0)) := by
  rw [Smooth.ext, Fin.sum_univ_one]
  let e := scalarEquiv (𝕜 := ℝ) (ι := ι) (n := n)
  have hd := e.toContinuousLinearMap.hasFDerivAt.comp (ambient q) F.hasFDerivAt
  rw [show fderiv ℝ (scalarTest F F.contDiff).toFun (ambient q) = _ from hd.fderiv]
  simp [e, scalarEquiv]

/-- The weighted divergence of a squared cutoff pairs to zero with a boundary score. -/
theorem boundary_pair_zero [IsFiniteMeasure ν] (β : ℝ) (c : ι → ι → ℝ)
    (g : ι → Amb n) (f w : ι → ℝ) (hf : ∀ x, g x ≠ 0 → f x = 0)
    (A : Matrix (Fin n) (Fin n) ℝ)
    {Y Y₂ : FormSp ℝ ν 1} {S₂ : FormSp ℝ ν 0}
    (hY₂ : IsLabelMul (fun l => f (l 0) ^ 2) Y Y₂)
    (hS₂ : Bg.GraphAdjoint (extGraph ℝ ν w 0) Y₂ S₂) :
    ⟪S₂, funCls ν (fun q => rotScore β c g (fun _ => 1) A (ambient q))⟫_ℝ = 0 := by
  let F := boundaryLinear β g A
  let a := scalarTest F F.contDiff
  obtain ⟨_, hZ, hG⟩ := (Bg.SmoothFormClass.proof ℝ ι n 0 a w).2.2 ν
  have hv : cls ν a.val = funCls ν (fun q =>
      rotScore β c g (fun _ => 1) A (ambient q)) := by
    rw [scalarTest_val]
    unfold funCls
    congr 1
    funext q I
    rw [funArr, funArr, boundaryLinear_eq β c g A]
  rw [← hv]
  rw [show ⟪S₂, cls ν a.val⟫_ℝ = ⟪Y₂, cls ν (a.ext w)⟫_ℝ from hS₂ _ hG]
  refine ScreenInterior.label_pair_zero f Y Y₂ _ hY₂ ?_
  filter_upwards [hZ] with q hq I hi
  change (cls ν (a.ext w)).val q = arr (a.ext w q) at hq
  rw [hq]
  have hg : g (I 0).1 = 0 := by
    by_contra h
    exact hi (hf _ h)
  simp [arr, a, scalarTest_ext_weighted, F, boundaryLinear_frame β g A q I hg]

end SigmaModel.FormCalc.ScoreLower
