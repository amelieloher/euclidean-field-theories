module

public import SigmaModel.Proofs.Obs.EdgeMap.Convolution

/-! Algebra of differences of absolutely convergent kernel products (L6801–L6804). -/

public section

namespace SigmaModel.Tools.EdgeSide

open ObsFold

/-- Difference of two products with absolutely bounded factors. -/
theorem kerMul_sub_split {X Y Z : Type} {K₁ K₂ : X → Y → ℝ} {J₁ J₂ : Y → Z → ℝ}
    (hK₁ : AbsBound K₁) (hK₂ : AbsBound K₂)
    (hJ₁ : AbsBound J₁) (hJ₂ : AbsBound J₂) (x : X) (z : Z) :
    kerMul K₁ J₁ x z - kerMul K₂ J₂ x z =
      kerMul (fun x y => K₁ x y-K₂ x y) J₁ x z +
      kerMul K₂ (fun y z => J₁ y z-J₂ y z) x z := by
  have h₁ := ((hK₁.mul hJ₁).1 x z).of_norm
  have h₂ := ((hK₂.mul hJ₁).1 x z).of_norm
  have h₃ := ((hK₂.mul hJ₂).1 x z).of_norm
  simp only [kerMul, sub_mul, mul_sub, h₁.tsum_sub h₂, h₂.tsum_sub h₃]
  ring

/-- Right multiplication by a fixed kernel is linear for bounded kernels. -/
theorem kerMul_sub_right {X Y Z : Type} {K : X → Y → ℝ} {J₁ J₂ : Y → Z → ℝ}
    (hK : AbsBound K) (hJ₁ : AbsBound J₁) (hJ₂ : AbsBound J₂) :
    (fun x z => kerMul K J₁ x z - kerMul K J₂ x z) =
      kerMul K (fun y z => J₁ y z-J₂ y z) := by
  funext x z
  simp only [kerMul, mul_sub, ((hK.mul hJ₁).1 x z).of_norm.tsum_sub
    ((hK.mul hJ₂).1 x z).of_norm]

/-- Left multiplication by a fixed kernel is linear for bounded kernels. -/
theorem kerMul_sub_left {X Y Z : Type} {K₁ K₂ : X → Y → ℝ} {J : Y → Z → ℝ}
    (hK₁ : AbsBound K₁) (hK₂ : AbsBound K₂) (hJ : AbsBound J) :
    (fun x z => kerMul K₁ J x z - kerMul K₂ J x z) =
      kerMul (fun x y => K₁ x y-K₂ x y) J := by
  funext x z
  simp only [kerMul, sub_mul, ((hK₁.mul hJ).1 x z).of_norm.tsum_sub
    ((hK₂.mul hJ).1 x z).of_norm]

end SigmaModel.Tools.EdgeSide
