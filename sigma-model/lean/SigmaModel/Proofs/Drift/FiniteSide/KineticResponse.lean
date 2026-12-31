module

public import SigmaModel.Proofs.Drift.FiniteSide.Kinetic
public import SigmaModel.Proofs.Drift.FiniteSide.Cosine
public import SigmaModel.Proofs.Drift.FiniteSide.HessianAlgebra
import SigmaModel.Proofs.Model.Free.FreeInverse

/-!
# The kinetic Hessian for `DriftFiniteSide`

At L2664 the Hessian of the angle energy is the periodized scalar free
form. The row sum is zero by invariance under constant angles.
-/

public section

namespace SigmaModel.DriftFiniteSide

private theorem cosine_sum_hessian {G : Type*} [Fintype G] (K : G → G → ℝ)
    (hs : ∀ x y, K x y = K y x) (hr : ∀ x, ∑ y, K x y = 0) (u v : G → ℝ) :
    angleHessian (fun a => (1 / 2 : ℝ) * ∑ x, ∑ y, K x y * Real.cos (a x - a y)) u v =
      ∑ x, ∑ y, K x y * u x * v y := by
  have hxy (x y : G) : ContDiffAt ℝ 2 (fun a : G → ℝ => Real.cos (a x - a y)) 0 := by fun_prop
  have hxy' (x y : G) :
      ContDiffAt ℝ 2 (fun a : G → ℝ => K x y * Real.cos (a x - a y)) 0 :=
    contDiffAt_const.mul (hxy x y)
  have hx (x : G) : ContDiffAt ℝ 2 (fun a : G → ℝ => ∑ y, K x y * Real.cos (a x - a y)) 0 :=
    ContDiffAt.sum fun y _ => hxy' x y
  rw [angleHessian_scale (ContDiffAt.sum fun x _ => hx x),
    angleHessian_sum Finset.univ (fun x _ => hx x)]
  simp_rw [angleHessian_sum Finset.univ (fun y _ => hxy' _ y),
    angleHessian_scale (hxy _ _), angleHessian_cos_diff]
  have h₀ : ∑ x, ∑ y, K x y * (u x * v x) = 0 := by
    simp only [← Finset.sum_mul, hr, zero_mul, Finset.sum_const_zero]
  have h₁ : ∑ x, ∑ y, K x y * (u y * v y) = 0 := by
    rw [Finset.sum_comm, ← h₀]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [hs y x]
  have h₂ : ∑ x, ∑ y, K x y * (u y * v x) = ∑ x, ∑ y, K x y * u x * v y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [hs y x]
      ring
  have he (x y : G) : K x y * -((u x - u y) * (v x - v y)) =
      (K x y * u x * v y + K x y * (u y * v x)) - (K x y * (u x * v x) + K x y * (u y * v y)) := by
    ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₀, h₁, h₂, add_zero, sub_zero]
  ring

theorem square_bareEnergy_hessian {n L w : ℕ} [NeZero L] [NeZero w]
    {φ : ℝ → ℝ} (hφ : IsBump φ) (hL : 8 ≤ L) {C : ℝ} {S : StepGeometry}
    (hS : S.IsValid φ L C) (i : ℕ) (hw : 3 ≤ w) {e v : Amb n} (h : IsFrame e v)
    (x y : Site w w) :
    angleHessian (fun a : Site w w → ℝ =>
      bareEnergy (Periods.square w w) S i (fun z => tilt h (a z)))
      (Pi.single x 1) (Pi.single y 1) = freeKernel φ L w i x y := by
  let K := freeKernel φ L w i
  have hK := FreeInverse.proof φ hφ L hL w (NeZero.pos w) i
  have hs (x y : Site w w) : K x y = K y x := hK.1.isHermitian.apply y x
  have hr (x : Site w w) : ∑ y, K x y = 0 := by
    have hrow := (hK.2.1 (fun _ => 1)).mpr ⟨1, fun _ => rfl⟩
    simpa [Matrix.mulVec, dotProduct] using congrFun hrow x
  have he : (fun a : Site w w → ℝ => bareEnergy (Periods.square w w) S i (fun z => tilt h (a z))) =
      fun a => (1 / 2 : ℝ) * ∑ x, ∑ y, K x y * Real.cos (a x - a y) := by
    funext a
    rw [square_bareEnergy_eq_cosine hS i hw h a]
    ring
  rw [he, cosine_sum_hessian K hs hr]
  simp [Pi.single_apply, mul_ite, K]

end SigmaModel.DriftFiniteSide
