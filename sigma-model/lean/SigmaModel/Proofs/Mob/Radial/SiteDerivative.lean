module

public import SigmaModel.Proofs.Spin.Grouped.Derivative

/-!
# Tangential site bounds
The pointwise derivative estimates in L5243 and L5248–L5250 are bounds in
fixed-centre seminorms, obtained by summing the tangential site derivatives.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinGrouped
open scoped ENNReal

/-- Estimate an ambient differential on a tangent field by its tangential site bounds. -/
theorem fderiv_le_site_sum {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (I → Amb n) → E) (q : Config I n) (u : I → Amb n)
    (hu : ∀ x, inner ℝ (q x : Amb n) (u x) = 0)
    (B : I → ℝ) (hB : ∀ x, spinSiteDeriv F q x ≤ ENNReal.ofReal (B x))
    (hB₀ : ∀ x, 0 ≤ B x) :
    ‖fderiv ℝ F (ambientConfig q) u‖ ≤ ∑ x, B x * ‖u x‖ := by
  classical
  have hsum : u = ∑ x, Pi.single x (u x) := by
    ext x
    simp
  nth_rw 1 [hsum]
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  by_cases hx : u x = 0
  · simp [hx]
  · let v := ‖u x‖⁻¹ • u x
    have hn : 0 < ‖u x‖ := norm_pos_iff.mpr hx
    have hv : ‖v‖ ≤ 1 := by
      rw [show ‖v‖ = ‖u x‖⁻¹ * ‖u x‖ by simp [v, norm_smul]]
      simp [hn.ne']
    have ht : inner ℝ (q x : Amb n) v = 0 := by
      simp [v, real_inner_smul_right, hu x]
    have hd := (site_value_le F q x v hv ht).trans
      (by simpa [ENNReal.toReal_ofReal (hB₀ x)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB x))
    have hvec : u x = ‖u x‖ • v := by
      rw [show ‖u x‖ • v = (‖u x‖ * ‖u x‖⁻¹) • u x by simp [v, smul_smul],
        mul_inv_cancel₀ hn.ne', one_smul]
    calc
      _ = ‖u x‖ * ‖fderiv ℝ F (ambientConfig q) (Pi.single x v)‖ := by
        nth_rw 1 [hvec]
        rw [Pi.single_smul, map_smul, norm_smul, Real.norm_of_nonneg hn.le]
      _ ≤ B x * ‖u x‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hd hn.le

/-- Apply the preceding estimate to velocities of the original spin seminorm. -/
theorem velocity_derivative_le {S : Finset Lattice} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ}
    (o : S) (F : (S → Amb n) → E) (q : Config S n) (u : S → Amb n)
    (hu : SpinVelocity o b q u) (B : S → ℝ)
    (hB : ∀ x, spinSiteDeriv F q x ≤ ENNReal.ofReal (B x)) (hB₀ : ∀ x, 0 ≤ B x) :
    ‖fderiv ℝ F (ambientConfig q) u‖ ≤
      spinNoise b * ∑ x, B x * euclNorm (x.1 - o.1) ^ 2 := by
  refine (fderiv_le_site_sum F q u (fun x => (hu x).1) B hB hB₀).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc
    _ ≤ B x * (spinNoise b * euclNorm (x.1 - o.1) ^ 2) :=
      mul_le_mul_of_nonneg_left (hu x).2 (hB₀ x)
    _ = _ := by ring

end SigmaModel.MobRadialBounds
