module

public import SigmaModel.Statements.Bg.Forms.Complex
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-!
# The closed exterior complex

Proof of `Bg.ExtGraphComplex` from the smooth complex identity at L4741 and L5752
and passage to the closed graph as at L7400.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

private theorem graph_next {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (w : ι → ℝ) :
    ∀ P ∈ extGraph 𝕜 ν w p, WithLp.toLp 2 (P.snd, 0) ∈ extGraph 𝕜 ν w (p + 1) := by
  let E := FormSp 𝕜 ν p
  let F := FormSp 𝕜 ν (p + 1)
  let H := FormSp 𝕜 ν (p + 1 + 1)
  let J := (WithLp.prodContinuousLinearEquiv 2 𝕜 F H).symm.toContinuousLinearMap
  let A := J.comp ((WithLp.sndL 2 𝕜 E F).prod (0 : WithLp 2 (E × F) →L[𝕜] H))
  let K := (extGraph 𝕜 ν w (p + 1)).comap A.toLinearMap
  have hK : IsClosed (K : Set (WithLp 2 (E × F))) :=
    (Submodule.isClosed_topologicalClosure _).preimage A.continuous
  suffices hle : extGraph 𝕜 ν w p ≤ K from fun P hP => hle hP
  apply Submodule.topologicalClosure_minimal _ _ hK
  apply Submodule.span_le.mpr
  rintro P ⟨a, _, hP⟩
  have hClass := ((SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν).2.1
  have hEq : P.snd = cls ν (a.ext w) := Subtype.ext (Lp.ext (hP.trans hClass.symm))
  change WithLp.toLp 2 (P.snd, 0) ∈ extGraph 𝕜 ν w (p + 1)
  have h := ((SmoothFormClass.proof 𝕜 ι n (p + 1) (a.d w) w).2.2 ν).2.2
  rw [a.val_d, a.ext_d] at h
  have hzero : cls ν (0 : Config ι n → Idx ι n (p + 1 + 1) → 𝕜) = 0 := by
    have he : (fun q : Config ι n => arr ((0 : Config ι n → Idx ι n (p + 1 + 1) → 𝕜) q)) =
        (0 : Config ι n → Arr 𝕜 ι n (p + 1 + 1)) := by
      funext q
      apply WithLp.ofLp_injective 2
      funext I
      exact mul_zero _
    rw [cls, he]
    simp
  rw [hEq, ← hzero]
  exact h

theorem ExtGraphComplex.proof : ExtGraphComplex.Stmt := by
  intro 𝕜 _ ι _ n p ν _ w
  refine ⟨fun V T h => graph_next ν w (WithLp.toLp 2 (V, T)) h, ?_⟩
  intro T V h P hP
  have hv := h (WithLp.toLp 2 (P.snd, 0)) (graph_next ν w P hP)
  simpa using hv.symm

end SigmaModel.Bg
