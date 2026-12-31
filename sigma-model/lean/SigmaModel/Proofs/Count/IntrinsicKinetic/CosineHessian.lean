module

public import SigmaModel.Proofs.Drift.FiniteSide.Cosine
public import SigmaModel.Proofs.Drift.FiniteSide.HessianAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cosine Hessian with a symmetric zero-row-sum kernel

For CountIntrinsicKinetic (L334–L337, L2664 and L6944).
The proof is adapted from the private lemma in this repository's
SigmaModel/Proofs/Drift/FiniteSide/KineticResponse.lean.
-/

public section

namespace SigmaModel.CountIntrinsicKinetic

open DriftFiniteSide

theorem cosine_sum_hessian {G : Type*} [Fintype G] (K : G → G → ℝ)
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

end SigmaModel.CountIntrinsicKinetic
