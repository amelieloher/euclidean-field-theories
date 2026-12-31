module

public import SigmaModel.Defs.Exp.Step
public import SigmaModel.Statements.Obs.Window
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Positive window covariance for `DensityTransferSmooth` (L1509–L1514). -/

public section

namespace SigmaModel.TransferSmooth

open Matrix
open scoped Matrix

open Classical in
/-- The lower quadratic estimate of `WindowBounds` implies positive definiteness. -/
theorem matC_posDef {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (B : Finset G')
    (m : Finset (Mark G G')) {c : ℝ} (hc : 0 < c)
    (h : ∀ f : G → ℝ, c * ∑ x ∈ X.free B m, f x ^ 2 ≤
      ∑ x ∈ X.free B m, ∑ y ∈ X.free B m, f x * X.covK B m x y * f y) :
    (X.matC B m).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext x y
    change (windowInv X.prec X.T.dist (X.free B m) X.range 0 y x +
      windowInv X.prec X.T.dist (X.free B m) X.range 0 x y) / 2 = _
    unfold StepOn.matC StepOn.covK windowCov
    ring
  · intro f hf
    let v : G → ℝ := fun x => if hx : x ∈ X.free B m then f ⟨x, hx⟩ else 0
    have hv (x : X.free B m) : v x = f x := dite_eq_left x.property
    have hsum (g : G → ℝ) :
        (∑ x : X.free B m, g x) = ∑ x ∈ X.free B m, g x :=
      Finset.sum_coe_sort _ _
    have hh := h v
    simp only [← hsum, hv] at hh
    have hsq : 0 < ∑ x, f x ^ 2 := by
      obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
        by_contra! hzero
        exact hf (funext hzero)
      exact (sq_pos_of_ne_zero hx).trans_le
        (Finset.single_le_sum (f := fun x => f x ^ 2) (fun y _ => sq_nonneg (f y))
          (Finset.mem_univ x))
    have hquad : c * ∑ x, f x ^ 2 ≤ f ⬝ᵥ (X.matC B m *ᵥ f) := by
      simpa only [dotProduct, mulVec, Finset.mul_sum, ← mul_assoc, StepOn.matC] using hh
    simpa only [star_trivial] using (mul_pos hc hsq).trans_le hquad

end SigmaModel.TransferSmooth
