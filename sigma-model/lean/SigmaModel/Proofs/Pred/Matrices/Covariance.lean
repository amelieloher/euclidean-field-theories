module

public import SigmaModel.Statements.Pred.MatrixFacts
import Mathlib.Tactic.Linarith

/-! CutCovarianceComparison, P2:L5455–5459.
-/

public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Matrix

namespace SigmaModel

theorem CutCovarianceComparison.proof : CutCovarianceComparison.Stmt := by
  intro g φ K hK hA f u hf
  have hq : ∀ (M : Matrix g.X g.X ℝ) v, quadratic M v = v ⬝ᵥ M *ᵥ v := by
    intro M v
    simp [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hAu : IsUnit (g.A φ K) := hA.isUnit
  set A := g.A φ K with hAdef
  set w := g.C φ K *ᵥ f with hw
  have h1 : A *ᵥ w = f := by
    rw [hw, Matrix.mulVec_mulVec]
    change (A * A⁻¹) *ᵥ f = f
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hAu), Matrix.one_mulVec]
  have hsymm : ∀ a b, a ⬝ᵥ K *ᵥ b = b ⬝ᵥ K *ᵥ a := by
    intro a b
    have := hK.1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    congr 2
  have hpos := hK.dotProduct_mulVec_nonneg (w - u)
  have hQ : 0 ≤ w ⬝ᵥ ((g.Q φ).transpose * g.Q φ) *ᵥ w := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : w ⬝ᵥ A *ᵥ w = w ⬝ᵥ K *ᵥ w + w ⬝ᵥ ((g.Q φ).transpose * g.Q φ) *ᵥ w := by
    change w ⬝ᵥ (K + _) *ᵥ w = _
    rw [Matrix.add_mulVec, dotProduct_add]
  have h3 : w ⬝ᵥ K *ᵥ u = w ⬝ᵥ f := by rw [hf]
  have h4 : quadratic (g.C φ K) f = w ⬝ᵥ f := by rw [hq, ← hw, dotProduct_comm]
  have h5 : ∑ x, f x * u x = u ⬝ᵥ K *ᵥ u := by rw [hf, dotProduct_comm]; rfl
  simp only [star_trivial, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct] at hpos
  rw [h1] at h2
  rw [h4, h5]
  have := hsymm u w
  linarith

end SigmaModel
