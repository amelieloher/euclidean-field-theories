module

public import SigmaModel.Statements.Bg.Sphere.Rotations
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# RotationFlow

A skew generator gives the orthogonal flow used at L3002–L3021 and L4100.
-/

public section

namespace SigmaModel.Bg

open ContinuousLinearMap NormedSpace

theorem rotationExp_add {n : ℕ} (A : Amb n →L[ℝ] Amb n) (s t : ℝ) :
    exp ((s + t) • A) = exp (s • A) * exp (t • A) := by
  let : NormedAlgebra ℚ (Amb n →L[ℝ] Amb n) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  rw [add_smul s t A]
  apply exp_add_of_commute
  ext1 v
  change s • A (t • A v) = t • A (s • A v)
  rw [map_smul, map_smul, smul_comm]

theorem rotationExp_zero {n : ℕ} (A : Amb n →L[ℝ] Amb n) :
    exp ((0 : ℝ) • A) = 1 :=
  (congrArg exp (zero_smul ℝ A)).trans exp_zero

theorem hasDerivAt_rotationExp_apply {n : ℕ} (A : Amb n →L[ℝ] Amb n)
    (t : ℝ) (v : Amb n) :
    HasDerivAt (fun s : ℝ => exp (s • A) v) (A (exp (t • A) v)) t := by
  have h := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t v)
  change HasDerivAt _ (A (exp (t • A) v) + exp (t • A) (0 : Amb n)) t at h
  simpa only [map_zero, add_zero] using h

theorem rotationExp_norm {n : ℕ} (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (t : ℝ) (v : Amb n) : ‖exp (t • A) v‖ = ‖v‖ := by
  have hskew : t • A ∈ skewAdjoint (Amb n →L[ℝ] Amb n) := by
    rw [skewAdjoint.mem_iff, star_eq_adjoint]
    ext1 v
    apply ext_inner_left ℝ
    intro u
    rw [adjoint_inner_right, neg_apply, inner_neg_right]
    simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [hA u v, mul_neg]
  let : NormedAlgebra ℚ (Amb n →L[ℝ] Amb n) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hu := Unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint hskew)
  have hnorm : inner ℝ (exp (t • A) v) (exp (t • A) v) = inner ℝ v v := by
    rw [← adjoint_inner_right, ← star_eq_adjoint]
    change inner ℝ v ((star (exp (t • A)) * exp (t • A)) v) = inner ℝ v v
    rw [hu.1]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simpa only [real_inner_self_eq_norm_sq] using hnorm)

@[expose] noncomputable def rotationExpIso {n : ℕ} (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (t : ℝ) : Amb n ≃ₗᵢ[ℝ] Amb n where
  toLinearEquiv :=
    { (exp (t • A) : Amb n →L[ℝ] Amb n).toLinearMap with
      invFun := (exp ((-t) • A) : Amb n →L[ℝ] Amb n)
      left_inv := fun v => by
        change (exp ((-t) • A) * exp (t • A)) v = v
        rw [← rotationExp_add, neg_add_cancel t, rotationExp_zero A]
        rfl
      right_inv := fun v => by
        change (exp (t • A) * exp ((-t) • A)) v = v
        rw [← rotationExp_add, add_neg_cancel t]
        exact DFunLike.congr_fun (rotationExp_zero A) v }
  norm_map' := rotationExp_norm A hA t

theorem rotationExpIso_apply {n : ℕ} (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (t : ℝ) (v : Amb n) : rotationExpIso A hA t v = exp (t • A) v := rfl

theorem RotationFlow.proof : RotationFlow.Stmt := by
  intro n A hA
  refine ⟨rotationExpIso A hA, fun _ _ => rfl, ?_, ?_, hasDerivAt_rotationExp_apply A⟩
  · intro v
    change exp ((0 : ℝ) • A) v = v
    exact DFunLike.congr_fun (rotationExp_zero A) v
  · intro s t v
    exact DFunLike.congr_fun (rotationExp_add A s t) v

end SigmaModel.Bg
