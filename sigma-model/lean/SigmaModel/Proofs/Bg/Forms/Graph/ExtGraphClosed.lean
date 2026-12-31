module

public import SigmaModel.Statements.Bg.Forms.Complex
import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
import SigmaModel.Proofs.Bg.Forms.Graph.SmoothFormDense

/-!
# Closability of the exterior derivative

Proof of `Bg.ExtGraphClosed` for the smooth cores at L224–L241 and the integration by
parts at L7400.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

theorem ExtGraphClosed.proof : ExtGraphClosed.Stmt := by
  intro 𝕜 _ ι _ n p U hU w
  let ν := expLaw U
  let := Codifferential.finite_expLaw hU.continuous
  have hd := SmoothFormDense.proof 𝕜 ι n p ν
  have hd' := SmoothFormDense.proof 𝕜 ι n (p + 1) ν
  have hadj (a : Smooth 𝕜 ι n (p + 1)) :
      GraphAdjoint (extGraph 𝕜 ν w p) (cls ν a.val) (cls ν (a.codiff U w)) :=
    (SmoothFormCodiff.proof 𝕜 ι n p U hU w a).2
  refine ⟨?_, hd.mono ?_, hd'.mono ?_⟩
  · intro T hT
    have hclosed : IsClosed {S : FormSp 𝕜 ν (p + 1) | ⟪S, T⟫_𝕜 = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : {S : FormSp 𝕜 ν (p + 1) | ∃ a : Smooth 𝕜 ι n (p + 1), S = cls ν a.val} ⊆
        {S : FormSp 𝕜 ν (p + 1) | ⟪S, T⟫_𝕜 = 0} := by
      rintro S ⟨a, rfl⟩
      simpa using (hadj a _ hT).symm
    have hzero : ⟪T, T⟫_𝕜 = 0 := closure_minimal hsub hclosed (hd' T)
    exact inner_self_eq_zero.mp hzero
  · rintro V ⟨a, rfl⟩
    exact ⟨cls ν (a.ext w), ((SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν).2.2⟩
  · rintro T ⟨a, rfl⟩
    exact ⟨_, hadj a⟩

end SigmaModel.Bg
