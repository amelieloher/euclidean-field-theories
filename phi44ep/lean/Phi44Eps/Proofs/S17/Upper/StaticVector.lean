module

public import Phi44Eps.Proofs.S17.Upper.Weighted

/-! # The norm of the static test vector

Paper line 7456. The mass of the window at scale `R` is bounded by
`C s^{-α}`, so its action on the wave from line 7397 costs at most
`C(R/s)^α` in the weighted norm.
-/

public section

open Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

open MobilityBounds

variable {M : ObsModel}

private theorem star_add (c R : ℝ) (x₀ : TorusSite M.N) (v w : M.Fld) :
    starNormSq c R x₀ (v + w) ≤ 2 * (starNormSq c R x₀ v + starNormSq c R x₀ w) := by
  unfold starNormSq
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [Pi.add_apply]
  calc _ ≤ Real.exp (2 * c * torusNorm (x - x₀) / R) * (2 * (v x ^ 2 + w x ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (v x - w x)]) (Real.exp_pos _).le
    _ = _ := by ring

private theorem star_nonneg (c R : ℝ) (x₀ : TorusSite M.N) (v : M.Fld) : 0 ≤ starNormSq c R x₀ v :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private theorem mat_mul_nonneg {A B : M.Mat} (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ x y, 0 ≤ B x y) :
    ∀ x y, 0 ≤ (A * B) x y := fun x y => sum_nonneg fun z _ => mul_nonneg (hA x z) (hB z y)

/-- The static test vector bound in terms of the four positive kernel
masses. The constant may be chosen before the lengths. -/
theorem static_vector_bound (ha : M.IsAdmissible) {R s r c C : ℝ} (hs : 0 < s) (hsR : s ≤ R) (hc : 0 ≤ c) (hC : 1 ≤ C)
    (hG : ∀ x y, 0 ≤ M.cov (.ofReal R) x y) (hD : ∀ x y, 0 ≤ M.window s (.ofReal R) x y)
    (hKR : mass ((c / 8) / R) (M.smooth R) ≤ C) (hKr : mass ((c / 8) / R) (M.smooth r) ≤ C)
    (hGR : mass ((c / 8) / R) (M.cov (.ofReal R)) ≤ C * R ^ M.α)
    (hDm : mass ((c / 8) / R) (M.window s (.ofReal R)) ≤ C * s ^ (-M.α))
    (u : M.Fld) (x₀ : TorusSite M.N) (hsupp : ∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ R) :
    let b := M.smooth r *ᵥ (M.smooth r *ᵥ (M.cov (.ofReal R) *ᵥ (M.smooth R *ᵥ u)))
    let v := M.smooth R *ᵥ u + M.window s (.ofReal R) *ᵥ b
    starNormSq (c / 8) R x₀ v ≤ 2 * (C ^ 2 + C ^ 10) * Real.exp (c / 4) * (R / s) ^ (2 * M.α) * sqNorm u := by
  dsimp only
  have hR := hs.trans_le hsR
  have hα : 0 ≤ M.α := by unfold ObsModel.α alphaExp; linarith only [ha.ε_nonneg]
  let a := (c / 8) / R
  let G := M.cov (.ofReal R)
  let D := M.window s (.ofReal R)
  let A := M.smooth R
  let Q := M.smooth r
  let B := D * Q * Q * G * A
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hC0 := zero_le_one.trans hC
  have hA0 : ∀ x y, 0 ≤ A x y := heat_nonneg (by positivity)
  have hQ0 : ∀ x y, 0 ≤ Q x y := heat_nonneg (by positivity)
  have hAc : IsConv A := isConv_heat _
  have hQc : IsConv Q := isConv_heat _
  have hGc : IsConv G := isConv_cov M _
  have hDc : IsConv D := isConv_window M _ _
  have hB0 : ∀ x y, 0 ≤ B x y := mat_mul_nonneg (mat_mul_nonneg (mat_mul_nonneg (mat_mul_nonneg hD hQ0) hQ0) hG) hA0
  have hBc : IsConv B := (((hDc.mul hQc).mul hQc).mul hGc).mul hAc
  have hmass (L : M.Mat) (hL : ∀ x, 0 ≤ L x 0) : 0 ≤ mass a L := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hL x)
  have hDQ : mass a (D * Q) ≤ C * s ^ (-M.α) * C :=
    (hDc.mass_mul_le (fun x => hD x 0) (fun x => hQ0 x 0) ha0).trans
      (mul_le_mul hDm hKr (hmass _ fun x => hQ0 x 0) (by positivity))
  have hDQQ : mass a (D * Q * Q) ≤ C * s ^ (-M.α) * C * C :=
    ((hDc.mul hQc).mass_mul_le (fun x => mat_mul_nonneg hD hQ0 x 0) (fun x => hQ0 x 0) ha0).trans
      (mul_le_mul hDQ hKr (hmass _ fun x => hQ0 x 0) (by positivity))
  have hDQQG : mass a (D * Q * Q * G) ≤ C * s ^ (-M.α) * C * C * (C * R ^ M.α) :=
    (((hDc.mul hQc).mul hQc).mass_mul_le (fun x => mat_mul_nonneg (mat_mul_nonneg hD hQ0) hQ0 x 0) (fun x => hG x 0) ha0).trans
      (mul_le_mul hDQQ hGR (hmass _ fun x => hG x 0) (by positivity))
  have hBm : mass a B ≤ C ^ 5 * (R / s) ^ M.α := by
    refine ((((hDc.mul hQc).mul hQc).mul hGc).mass_mul_le
      (fun x => mat_mul_nonneg (mat_mul_nonneg (mat_mul_nonneg hD hQ0) hQ0) hG x 0) (fun x => hA0 x 0) ha0).trans ?_
    refine (mul_le_mul hDQQG hKR (hmass _ fun x => hA0 x 0) (by positivity)).trans_eq ?_
    rw [Real.div_rpow hR.le hs.le, div_eq_mul_inv, Real.rpow_neg hs.le]
    ring
  have e : M.smooth R *ᵥ u + M.window s (.ofReal R) *ᵥ (M.smooth r *ᵥ (M.smooth r *ᵥ (G *ᵥ (M.smooth R *ᵥ u)))) = A *ᵥ u + B *ᵥ u := by
    change A *ᵥ u + D *ᵥ (Q *ᵥ (Q *ᵥ (G *ᵥ (A *ᵥ u)))) = _
    simp only [B, ← Matrix.mulVec_mulVec]
  have hAu := (star_convolution (div_nonneg hc (by norm_num)) hR hAc hA0 u x₀).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hmass _ fun x => hA0 x 0) hKR 2) (star_nonneg _ _ _ _))
  have hBu := (star_convolution (div_nonneg hc (by norm_num)) hR hBc hB0 u x₀).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hmass _ fun x => hB0 x 0) hBm 2) (star_nonneg _ _ _ _))
  have hratio : 1 ≤ (R / s) ^ M.α := Real.one_le_rpow ((one_le_div hs).2 hsR) hα
  rw [e]
  refine (star_add _ _ _ _ _).trans ?_
  calc _ ≤ 2 * (C ^ 2 * ((R / s) ^ M.α) ^ 2 * starNormSq (c / 8) R x₀ u + (C ^ 5 * (R / s) ^ M.α) ^ 2 * starNormSq (c / 8) R x₀ u) :=
        mul_le_mul_of_nonneg_left (add_le_add (hAu.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hratio)) (star_nonneg _ _ _ _))) hBu) (by norm_num)
    _ = 2 * (C ^ 2 + C ^ 10) * ((R / s) ^ M.α) ^ 2 * starNormSq (c / 8) R x₀ u := by ring
    _ ≤ 2 * (C ^ 2 + C ^ 10) * ((R / s) ^ M.α) ^ 2 * (Real.exp (2 * (c / 8)) * sqNorm u) :=
      mul_le_mul_of_nonneg_left (star_support (div_nonneg hc (by norm_num)) hR u x₀ hsupp) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast ((R / s) ^ M.α), ← Real.rpow_mul (div_nonneg hR.le hs.le)]
      push_cast
      rw [show 2 * (c / 8) = c / 4 by ring, show M.α * 2 = 2 * M.α by ring]
      ring

end Phi44Eps.Proofs.Upper
