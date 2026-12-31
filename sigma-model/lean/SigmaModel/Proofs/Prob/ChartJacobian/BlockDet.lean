module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
Block determinant calculus for ProbSphereChartJacobian (P2:L1840–1845).
-/

public section

namespace SigmaModel.ProbChart

open LinearMap

/-- The determinant of a linear map with zero lower left block. -/
theorem det_block_upper {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (A : (E × H) →ₗ[ℝ] E × H) (B : E →ₗ[ℝ] E) (C : H →ₗ[ℝ] H)
    (h₁ : ∀ x, (A (x, 0)).1 = B x) (h₂ : ∀ x, (A x).2 = C x.2) :
    LinearMap.det A = LinearMap.det B * LinearMap.det C := by
  classical
  let b := Module.Free.chooseBasis ℝ E
  let c := Module.Free.chooseBasis ℝ H
  let D := LinearMap.toMatrix c b ((LinearMap.fst ℝ E H).comp
    (A.comp (LinearMap.inr ℝ E H)))
  have h : LinearMap.toMatrix (b.prod c) (b.prod c) A =
      Matrix.fromBlocks (LinearMap.toMatrix b b B) D 0 (LinearMap.toMatrix c c C) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix, D, h₁, h₂]
  rw [← LinearMap.det_toMatrix (b.prod c), h, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- The determinant of a linear map with zero upper right block. -/
theorem det_block_lower {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (A : (E × H) →ₗ[ℝ] E × H) (B : E →ₗ[ℝ] E) (C : H →ₗ[ℝ] H)
    (h₁ : ∀ x, (A x).1 = B x.1) (h₂ : ∀ y, (A (0, y)).2 = C y) :
    LinearMap.det A = LinearMap.det B * LinearMap.det C := by
  let e := LinearEquiv.prodComm ℝ E H
  let A' := e.toLinearMap.comp (A.comp e.symm.toLinearMap)
  have h : LinearMap.det A' = LinearMap.det C * LinearMap.det B :=
    det_block_upper A' C B (fun y => h₂ y) (fun x => h₁ (x.2, x.1))
  have he : LinearMap.det A' = LinearMap.det A := by
    simpa only [A', LinearMap.comp_assoc] using LinearMap.det_conj A e
  rw [he, mul_comm] at h
  exact h

/-- Determinant comparison for two maps to a common coordinate space.
The two frames are allowed to differ by a volume-preserving linear automorphism. -/
theorem abs_det_ratio {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (a b : V ≃ₗ[ℝ] W) (Q R : V →ₗ[ℝ] W) (U : W →ₗ[ℝ] V) (A : V →ₗ[ℝ] V)
    (h : |LinearMap.det (a.symm.toLinearMap.comp b.toLinearMap)| = 1) :
    |LinearMap.det (R.comp (A.comp U))| * |LinearMap.det (Q.comp a.symm.toLinearMap)| =
      |LinearMap.det A| * |LinearMap.det (R.comp b.symm.toLinearMap)| *
        |LinearMap.det (Q.comp U)| := by
  have hq : Q.comp U =
      (Q.comp a.symm.toLinearMap).comp (a.toLinearMap.comp U) := by
    apply LinearMap.ext
    intro x
    simp
  have hr : R.comp (A.comp U) =
      (R.comp b.symm.toLinearMap).comp
        ((b.toLinearMap.comp (A.comp a.symm.toLinearMap)).comp (a.toLinearMap.comp U)) := by
    apply LinearMap.ext
    intro x
    simp
  have ha : b.toLinearMap.comp (A.comp a.symm.toLinearMap) =
      (b.toLinearMap.comp a.symm.toLinearMap).comp
        (a.toLinearMap.comp (A.comp a.symm.toLinearMap)) := by
    apply LinearMap.ext
    intro x
    simp
  have hab : LinearMap.det (b.toLinearMap.comp a.symm.toLinearMap) =
      LinearMap.det (a.symm.toLinearMap.comp b.toLinearMap) := by
    have hh := LinearMap.det_conj (b.toLinearMap.comp a.symm.toLinearMap) a.symm
    have hmap : a.symm.toLinearMap.comp
        ((b.toLinearMap.comp a.symm.toLinearMap).comp a.toLinearMap) =
          a.symm.toLinearMap.comp b.toLinearMap := by
      apply LinearMap.ext
      intro x
      simp
    simp only [LinearEquiv.symm_symm, LinearMap.comp_assoc] at hh hmap
    rw [hmap] at hh
    exact hh.symm
  have hc : LinearMap.det (a.toLinearMap.comp (A.comp a.symm.toLinearMap)) =
      LinearMap.det A := by
    simpa only [LinearMap.comp_assoc] using LinearMap.det_conj A a
  simp only [hr, hq, ha, LinearMap.det_comp, hc, hab, abs_mul, h, one_mul]
  ring

end SigmaModel.ProbChart
