module

public import SigmaModel.Proofs.Field.Reverse.Generator
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame

/-! # Quadratic rotation generator (P2:L6405–6419).
The chain rule on a squared norm of a linear observable.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.BondDrift

open Bg

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem rot_quad (L : (ι → Amb n) →L[ℝ] E) (c : ℝ)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (v : ι → Amb n) :
    rotDeriv x A (fun w => ‖L w‖ ^ 2 - c) v =
      2 * ⟪L v, L (siteGenerator x A v)⟫_ℝ := by
  unfold rotDeriv
  rw [fderiv_sub_const, L.hasFDerivAt.norm_sq.fderiv]
  simp

private theorem rot_quad_twice (L : (ι → Amb n) →L[ℝ] E) (c : ℝ)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (v : ι → Amb n) :
    rotDeriv x A (rotDeriv x A (fun w => ‖L w‖ ^ 2 - c)) v =
      2 * ‖L (siteGenerator x A v)‖ ^ 2 +
      2 * ⟪L v, L (siteGenerator x A (siteGenerator x A v))⟫_ℝ := by
  rw [show rotDeriv x A (fun w => ‖L w‖ ^ 2 - c) =
    (fun w => 2 * ⟪L w, L (siteGenerator x A w)⟫_ℝ) from funext (rot_quad L c x A)]
  let M := L.comp (siteGenerator x A)
  unfold rotDeriv
  change fderiv ℝ (fun w => 2 * ⟪L w, M w⟫_ℝ) v (siteGenerator x A v) = _
  rw [((L.hasFDerivAt.inner ℝ M.hasFDerivAt).const_mul 2).fderiv]
  simp [M, fderivInnerCLM, mul_add, add_comm]

/-- The signed rotation generator on a centred squared norm of a linear map. -/
theorem quad_generator (V : (ι → Amb n) → ℝ) (L : (ι → Amb n) →L[ℝ] E)
    (c : ℝ) (v : ι → Amb n) :
    spinDiffusionGen V (fun w => ‖L w‖ ^ 2 - c) v =
      2 * (∑ x, ∑ a : RotPlane n, ‖L (siteGenerator x (planeGenerator a) v)‖ ^ 2) +
      2 * ⟪L v, ∑ x, ∑ a : RotPlane n,
        (L (siteGenerator x (planeGenerator a) (siteGenerator x (planeGenerator a) v)) -
          rotDeriv x (planeGenerator a) V v • L (siteGenerator x (planeGenerator a) v))⟫_ℝ := by
  simp only [spinDiffusionGen, freeSpinGen, rot_quad, rot_quad_twice,
    Finset.sum_add_distrib, Finset.mul_sum, inner_sum, inner_sub_right, real_inner_smul_right,
    Finset.sum_sub_distrib]
  ring_nf
  simp_rw [Finset.sum_mul]

end

end SigmaModel.BondDrift
