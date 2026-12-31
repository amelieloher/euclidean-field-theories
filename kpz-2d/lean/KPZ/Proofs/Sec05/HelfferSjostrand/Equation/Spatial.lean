module

import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Jets
public import KPZ.Proofs.Foundations.Flow.Existence.Drift
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Spatial drift in the tangent equation

Multiplying the difference of the spatial drifts of (2.2) by the exponential of the difference
of the heights gives, at time zero, the operator `½Δa + ∇h·∇a` of (2.4).
-/

open KPZ.Foundations.FlowExistence
open scoped Laplacian InnerProductSpace

namespace KPZ.HelfferSjostrand.Equation

private theorem second_direction {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (x b : Plane) :
    iteratedFDeriv ℝ 2 u x ![b, b] = fderiv ℝ (fun y => fderiv ℝ u y b) x b := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 u) x :=
    hu.differentiable_iteratedFDeriv (by norm_num) x
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  congr 2

private theorem laplacian_exp {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (x : Plane) :
    Δ (fun y => Real.exp (u y)) x = Real.exp (u x) * ((Δ u) x + ‖fderiv ℝ u x‖ ^ 2) := by
  have hd := hu.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have he (y : Plane) :
      fderiv ℝ (fun y => Real.exp (u y)) y = Real.exp (u y) • fderiv ℝ u y :=
    ((hd y).hasFDerivAt.exp).fderiv
  have h₂ (b : Plane) :
      fderiv ℝ (fun y => fderiv ℝ (fun z => Real.exp (u z)) y b) x b =
        Real.exp (u x) * (fderiv ℝ (fun y => fderiv ℝ u y b) x b + (fderiv ℝ u x b)^2) := by
    simp_rw [he, smul_apply, smul_eq_mul]
    have hb : Differentiable ℝ (fun y => fderiv ℝ u y b) :=
      ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const).differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hm := (hd x).hasFDerivAt.exp.mul (hb x).hasFDerivAt
    change (fderiv ℝ ((fun y => Real.exp (u y)) * fun y => fderiv ℝ u y b) x) b = _
    rw [hm.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hex : ContDiff ℝ 2 (fun y => Real.exp (u y)) := Real.contDiff_exp.comp hu
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ axis, axis.norm_dual]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [second_direction hex, second_direction hu]
  exact h₂ (axis i)

private theorem laplacian_add_const {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (x : Plane) (c : ℝ) :
    Δ (fun y => u y + c) x = Δ u x := by
  have hc : ContDiffAt ℝ 2 (fun _ : Plane => c) x := contDiffAt_const
  have he := (hu.contDiffAt (x := x)).laplacian_add hc
  have hform : (fun y => u y + c) = u + (fun _ => c) := by
    funext y
    exact (Pi.add_apply u (fun _ => c) y).symm
  rw [hform]
  simpa only [InnerProductSpace.laplacian_const, Pi.add_apply, Pi.zero_apply, add_zero] using he

private theorem fderiv_add_const_apply {u : Plane → ℝ} (hu : Differentiable ℝ u)
    (x : Plane) (c : ℝ) :
    fderiv ℝ (fun y => u y + c) x = fderiv ℝ u x :=
  ((hu x).hasFDerivAt.add_const c).fderiv

/-- At the initial height `h`, the tangent drift on the test direction `a` is `½Δa + ∇h·∇a`, the
operator paired with the field in (2.4). -/
public theorem tangent_initial_drift {h h' a : Plane → ℝ}
    (hh : ContDiff ℝ 2 h) (hh' : ContDiff ℝ 2 h') (ha : ContDiff ℝ 2 a)
    (c w : ℝ) (he : ∀ x, Real.exp (h' x - h x) = a x + c) (x : Plane) :
    Real.exp (h' x - h x) * (kpzDrift w h' x - kpzDrift w h x) =
      Δ a x / 2 + fderiv ℝ h x (gradient a x) := by
  let u := h' - h
  let z := Real.exp (u x)
  have hu : ContDiff ℝ 2 u := hh'.sub hh
  have hd := hu.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have he' : (fun y => Real.exp (u y)) = fun y => a y + c := funext he
  have haD := ha.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hderiv : fderiv ℝ a x = z • fderiv ℝ u x := by
    rw [← fderiv_add_const_apply haD x c, ← he']
    exact (hd x).hasFDerivAt.exp.fderiv
  have hlap : Δ a x = z * (Δ u x + ‖fderiv ℝ u x‖ ^ 2) := by
    rw [← laplacian_add_const ha x c, ← he', laplacian_exp hu]
  have hgrad : gradient a x = z • gradient u x := by
    change (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ a x) =
      z • (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ u x)
    rw [hderiv, map_smul]
  have huD : fderiv ℝ u x = fderiv ℝ h' x - fderiv ℝ h x :=
    fderiv_sub ((hh'.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) x)
      ((hh.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) x)
  have huL : Δ u x = Δ h' x - Δ h x := hh'.contDiffAt.laplacian_sub hh.contDiffAt
  have hdual (f : Plane → ℝ) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
    (InnerProductSpace.toDual ℝ Plane).symm.norm_map _
  have hinner (f : Plane → ℝ) (v : Plane) : ⟪gradient f x, v⟫_ℝ = fderiv ℝ f x v :=
    InnerProductSpace.toDual_symm_apply
  have hg : gradient h' x = gradient h x + gradient u x := by
    change (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ h' x) =
      (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ h x) +
        (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ u x)
    rw [huD, map_sub]
    abel
  have hnorm : ‖fderiv ℝ h' x‖ ^ 2 =
      ‖fderiv ℝ h x‖ ^ 2 + 2 * fderiv ℝ h x (gradient u x) + ‖fderiv ℝ u x‖ ^ 2 := by
    rw [← hdual h', hg, norm_add_sq_real, hdual h, hdual u, hinner]
  change z * (kpzDrift w h' x - kpzDrift w h x) = _
  rw [hlap, huL, hgrad, map_smul, smul_eq_mul, kpzDrift, kpzDrift, hnorm]
  ring

end KPZ.HelfferSjostrand.Equation
