module

public import SigmaModel.Defs.Grad.Metric
public import SigmaModel.Proofs.Loc.FreeMoment.Stein
public import SigmaModel.Proofs.Tools.SphereBasics.Geometry

/-!
# Projected increments for GradVelocityPositiveForms
P2:L3339–3345,L3422–3426. The normal component from tangency supplies
a second chord in the tangential rotation estimate.
-/

public section

namespace SigmaModel.GradVelocityPositiveForms

open Bg

variable {n : ℕ}

@[expose] noncomputable def projection (e : Amb n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ e).smulRight e

@[simp] theorem projection_apply (e s : Amb n) : projection e s = spinProj e s := rfl

theorem projection_le (e : Sph n) (s : Amb n) : ‖projection e s‖ ≤ ‖s‖ :=
  Tools.spinProj_norm_le e s

theorem projection_sub_bound (q e : Sph n) (v : Amb n) :
    ‖projection q v - projection e v‖ ≤ 2 * ‖(q : Amb n) - e‖ * ‖v‖ := by
  have h : projection q v - projection e v =
      -(inner ℝ ((q : Amb n) - (e : Amb n)) v • (q : Amb n) +
        inner ℝ (e : Amb n) v • ((q : Amb n) - (e : Amb n))) := by
    simp only [projection_apply, spinProj, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [h, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Tools.spin_norm q, mul_one]
  have h₁ := abs_real_inner_le_norm ((q : Amb n) - (e : Amb n)) v
  have h₂ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (e : Amb n) v)
    (norm_nonneg ((q : Amb n) - (e : Amb n)))
  rw [Tools.spin_norm e, one_mul] at h₂
  linarith only [h₁, h₂, show 2 * ‖(q : Amb n) - e‖ * ‖v‖ =
    ‖(q : Amb n) - e‖ * ‖v‖ + ‖v‖ * ‖(q : Amb n) - e‖ by ring]

theorem abs_inner_chord (e q : Sph n) :
    |inner ℝ (e : Amb n) ((q : Amb n) - (e : Amb n))| = ‖(q : Amb n) - e‖ ^ 2 / 2 := by
  have hh : inner ℝ (e : Amb n) (q : Amb n) ≤ 1 := by
    simpa only [Tools.spin_norm, one_mul] using
      (le_abs_self _).trans (abs_real_inner_le_norm (e : Amb n) (q : Amb n))
  rw [inner_sub_right, real_inner_self_eq_norm_sq, Tools.spin_norm, one_pow,
    abs_of_nonpos (sub_nonpos.mpr hh), norm_sub_sq_real, Tools.spin_norm, Tools.spin_norm,
    real_inner_comm (q : Amb n) (e : Amb n)]
  ring

theorem projected_generator (e : Sph n) {u : Amb n} (hu : inner ℝ (e : Amb n) u = 0)
    (s : Amb n) : projection e (spinGenerator e u s) = inner ℝ (e : Amb n) s • u := by
  have h₁ : projection e u = u := by simp [projection_apply, spinProj, hu]
  have h₂ : projection e (e : Amb n) = 0 := by simp [spinProj]
  rw [LocFreeMoment.spinGenerator_apply, map_sub, map_smul, map_smul, h₁, h₂, smul_zero, sub_zero]

theorem generator_sub_bound (e q : Sph n) (u w : Amb n) :
    ‖spinGenerator q w - spinGenerator e u‖ ≤ 2 * (‖w - u‖ + ‖(q : Amb n) - e‖ * ‖u‖) := by
  have h : spinGenerator q w - spinGenerator e u =
      spinGenerator q (w - u) + spinGenerator ((q : Amb n) - (e : Amb n)) u := by
    apply ContinuousLinearMap.ext
    intro r
    simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply,
      Pi.add_apply,
      LocFreeMoment.spinGenerator_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  have h₁ := LocFreeMoment.spinGenerator_norm (q : Amb n) (w - u)
  rw [Tools.spin_norm, mul_one] at h₁
  have h₂ := LocFreeMoment.spinGenerator_norm ((q : Amb n) - (e : Amb n)) u
  linarith only [h₁, h₂, show 2 * (‖w - u‖ + ‖(q : Amb n) - e‖ * ‖u‖) =
    2 * ‖w - u‖ + 2 * ‖(q : Amb n) - e‖ * ‖u‖ by ring]

theorem projection_sq (e : Sph n) (v : Amb n) :
    ‖projection e v‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ (e : Amb n) v ^ 2 := by
  rw [projection_apply, spinProj, norm_sub_sq_real, norm_smul, Tools.spin_norm, mul_one,
    real_inner_smul_right, real_inner_comm v (e : Amb n), Real.norm_eq_abs, sq_abs]
  ring

theorem projected_generator_sub (e q : Sph n) {u w : Amb n}
    (hu : inner ℝ (e : Amb n) u = 0) :
    ‖projection e (spinGenerator q w e) - u‖ ≤
      ‖projection e (w - u)‖ +
        ‖(q : Amb n) - e‖ ^ 2 / 2 * ‖u‖ + ‖w - u‖ * ‖(q : Amb n) - e‖ := by
  have hue : projection e u = u := by simp [spinProj, hu]
  have hee : projection e (e : Amb n) = 0 := by simp [spinProj]
  have h : projection e (spinGenerator q w e) - u =
      inner ℝ (q : Amb n) (e : Amb n) • projection e (w - u) +
      (inner ℝ (q : Amb n) (e : Amb n) - 1) • u -
      inner ℝ w (e : Amb n) • projection e ((q : Amb n) - (e : Amb n)) := by
    simp only [LocFreeMoment.spinGenerator_apply, map_sub, map_smul, hue, hee, sub_smul,
      one_smul, smul_sub, sub_zero]
    abel
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    have hh := abs_real_inner_le_norm (q : Amb n) (e : Amb n)
    rw [Tools.spin_norm q, Tools.spin_norm e, one_mul] at hh
    exact mul_le_of_le_one_left (norm_nonneg _) hh
  · rw [norm_smul, Real.norm_eq_abs, real_inner_comm (e : Amb n) (q : Amb n)]
    have hh := abs_inner_chord e q
    rw [inner_sub_right, real_inner_self_eq_norm_sq, Tools.spin_norm, one_pow] at hh
    exact (congrArg (fun r : ℝ => r * ‖u‖) hh).le
  · rw [norm_smul, Real.norm_eq_abs]
    have hh := abs_real_inner_le_norm (w - u) (e : Amb n)
    have hu' : inner ℝ u (e : Amb n) = 0 := (real_inner_comm _ _).trans hu
    rw [inner_sub_left, hu', sub_zero, Tools.spin_norm, mul_one] at hh
    exact mul_le_mul hh (projection_le e _) (norm_nonneg _) (norm_nonneg _)

end SigmaModel.GradVelocityPositiveForms
