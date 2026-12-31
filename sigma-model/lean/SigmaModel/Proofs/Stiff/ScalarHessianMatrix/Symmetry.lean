module

public import SigmaModel.Defs.Compact.Energy
import SigmaModel.Proofs.Compact.Quartic.Alignment
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The scalar Hessian of a rotation invariant energy (P2:L2602–2604)

Target `ScalarHessianMatrix`, for every side and every `n ≥ 2`: the scalar Hessian of a smooth
rotation invariant energy is a symmetric matrix with zero row sums. Symmetry is that of the second
derivative at a constant field. The row sums vanish because the second derivative vanishes when one
of its arguments is a constant field.

`CutScalarHessian.proof` is the same argument, stated for sides at least three.
-/

public section

open SigmaModel.Compact SigmaModel.CompactQuartic

namespace SigmaModel.ScalarHessianMatrix

/-- The scalar Hessian of a smooth rotation invariant energy on any square torus is symmetric
and has zero row sums. -/
theorem symm_and_sum_eq_zero {R n : ℕ} [NeZero R] (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    (hK : IsScalarHessian U K) :
    K.transpose = K ∧ ∀ x, ∑ y, K x y = 0 := by
  -- a unit spin `e` and a unit tangent vector `u` at `e`
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let e : Sph n := ⟨EuclideanSpace.single a (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]
    norm_num⟩
  let u : Bg.SpinTangent e := ⟨EuclideanSpace.single b (1 : ℝ), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.single, a, b]⟩
  have hu : inner ℝ (u : Amb n) (u : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖EuclideanSpace.single b (1 : ℝ)‖ ^ 2 = 1
    rw [PiLp.norm_single]
    norm_num
  -- the entries of `K` are the second derivatives in the direction `u` at the constant field
  let H := fderiv ℝ (fderiv ℝ (normalizedExtension U)) (aligned e)
  have hentry (x y : Site R R) :
      H (Pi.single x (u : Amb n)) (Pi.single y (u : Amb n)) = K x y := by
    have h := hK e x y u u
    rw [hu, mul_one] at h
    unfold jet at h
    unfold H aligned
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hs := (smooth_at_config hU (aligned_mem_chart e hτ)).isSymmSndFDerivAt (by simp)
  have hsym (x y : Site R R) : K x y = K y x := by
    rw [← hentry x y, ← hentry y x]
    exact hs.eq _ _
  refine ⟨Matrix.ext fun x y => hsym y x, fun x => ?_⟩
  -- the constant field in the direction `u` is in the kernel
  have hz := hessian_constant_slot hU hInv hτ e (u : Amb n) (Pi.single x (u : Amb n))
  rw [iteratedFDeriv_two_apply] at hz
  change H (fun _ => (u : Amb n)) (Pi.single x (u : Amb n)) = 0 at hz
  have hsum : (fun _ : Site R R => (u : Amb n)) = ∑ y, Pi.single y (u : Amb n) :=
    (Finset.univ_sum_single _).symm
  rw [hsum, map_sum] at hz
  simp only [sum_apply, hentry] at hz
  calc
    ∑ y, K x y = ∑ y, K y x := Finset.sum_congr rfl fun y _ => hsym x y
    _ = 0 := hz

end SigmaModel.ScalarHessianMatrix
