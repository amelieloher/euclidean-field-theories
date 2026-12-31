module

public import SigmaModel.Statements.Pred.Incoming
public import SigmaModel.Proofs.Compact.Quartic.Alignment
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# CutScalarHessian (P2:L2382)
Symmetry of the ambient Hessian and its cancellation against constant tangent fields.
-/

public section

open SigmaModel.Compact SigmaModel.CompactQuartic

namespace SigmaModel

theorem CutScalarHessian.proof : CutScalarHessian.Stmt := by
  intro n R _ hn _ τ hτ U K hU hInv hK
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
  refine ⟨Matrix.ext fun x y => hsym y x, ?_⟩
  intro x
  have hz := hessian_constant_slot hU hInv hτ e (u : Amb n) (Pi.single x (u : Amb n))
  rw [iteratedFDeriv_two_apply] at hz
  change H (fun _ => (u : Amb n)) (Pi.single x (u : Amb n)) = 0 at hz
  have hsum : (fun _ : Site R R => (u : Amb n)) = ∑ y, Pi.single y (u : Amb n) := by
    funext y
    simp
  rw [hsum, map_sum] at hz
  simp only [sum_apply, hentry] at hz
  calc
    ∑ y, K x y = ∑ y, K y x := Finset.sum_congr rfl fun y _ => hsym x y
    _ = 0 := hz

end SigmaModel
