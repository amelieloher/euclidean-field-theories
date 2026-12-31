module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Row bounds on the derivative of a matrix residual imply a sup-norm
Lipschitz bound on convex sets, as needed for ImplicitBallRoot, P2:L1049–1051. -/

public section

open scoped Matrix Matrix.Norms.Operator

namespace SigmaModel.GeomImplicit

/-- Mean-value estimate for a coordinate map after subtracting a linear map. -/
theorem residual_norm_sub_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (A : Matrix Y X ℝ) (F : (X → ℝ) → Y → ℝ) {s : Set (X → ℝ)} (hs : Convex ℝ s)
    (hF : ∀ z ∈ s, DifferentiableAt ℝ F z) {q : ℝ} (hq : 0 ≤ q)
    (hrow : ∀ z ∈ s, ∀ x, ∑ y, |fderiv ℝ F z (Pi.single y 1) x - A x y| ≤ q)
    {u v : X → ℝ} (hu : u ∈ s) (hv : v ∈ s) :
    ‖(A *ᵥ u - F u) - (A *ᵥ v - F v)‖ ≤ q * ‖u - v‖ := by
  let L := LinearMap.toContinuousLinearMap A.mulVecLin
  have hL (z : X → ℝ) : L z = A *ᵥ z := by
    rw [show L = LinearMap.toContinuousLinearMap A.mulVecLin from rfl,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
  let H : (X → ℝ) → Y → ℝ := fun z => A *ᵥ z - F z
  have hd (z : X → ℝ) (hz : z ∈ s) :
      HasFDerivAt H (L - fderiv ℝ F z) z := by
    have he : H = (fun z => L z - F z) := funext fun z => by rw [hL]
    rw [he]
    exact L.hasFDerivAt.sub (hF z hz).hasFDerivAt
  have hb (z : X → ℝ) (hz : z ∈ s) : ‖fderiv ℝ H z‖ ≤ q := by
    rw [(hd z hz).fderiv, ← Matrix.linfty_opNorm_toMatrix, Matrix.linfty_opNorm_def,
      ← Real.coe_toNNReal q hq, NNReal.coe_le_coe]
    apply Finset.sup_le
    intro x _
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal q hq]
    simp only [coe_nnnorm, Real.norm_eq_abs, LinearMap.toMatrix'_apply,
      ContinuousLinearMap.coe_coe, sub_apply, hL, Matrix.mulVec_single, Matrix.col,
      MulOpposite.op_one, one_smul, Pi.sub_apply, Matrix.transpose_apply]
    simpa only [abs_sub_comm] using hrow z hz x
  exact hs.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hd z hz).differentiableAt)
    hb hv hu

end SigmaModel.GeomImplicit
