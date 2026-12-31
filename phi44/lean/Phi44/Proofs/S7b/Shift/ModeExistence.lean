module

public import Phi44.Defs.S7b.ModeShift
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Bounded

/-! Existence of the shifted integration center used at paper line 1575. -/

public section

open Filter
open scoped ContDiff

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem shift_second_partial_along {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ 2 W)
    (z d : X → ℝ) :
    fderiv ℝ (fderiv ℝ W) z d d =
      ∑ i, ∑ j, d i * sitePartial i (sitePartial j W) z * d j := by
  have he (i j : X) : sitePartial i (sitePartial j W) z =
      fderiv ℝ (fderiv ℝ W) z (Pi.single i 1) (Pi.single j 1) := by
    have hd := (hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z
    let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : X → ℝ)
    have h := (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    exact congrArg (fun D : (X → ℝ) →L[ℝ] ℝ => D (Pi.single i 1)) h
  have hd : (∑ i, d i • (Pi.single i 1 : X → ℝ)) = d := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  nth_rw 1 2 [← hd]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A positive global Hessian bound gives a quadratic lower bound from the origin. -/
theorem shift_tangent_lower {W : (X → ℝ) → ℝ} {c : ℝ} (hW : ContDiff ℝ 2 W)
    (hH : HessianGE c W) (z : X → ℝ) :
    W 0 + fderiv ℝ W 0 z + (c / 2) * (∑ i, z i ^ 2) ≤ W z := by
  let A := c * ∑ i, z i ^ 2
  let f := fun t : ℝ => W (t • z) - A / 2 * t ^ 2
  let g := fun t : ℝ => fderiv ℝ W (t • z) z - A * t
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => s • z) z t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const z
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    have hd := (hW.differentiable (by norm_num) (t • z)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have hq : HasDerivAt (fun s : ℝ => A / 2 * s ^ 2) (A * t) t := by
      convert (((hasDerivAt_id' t).pow 2).const_mul (A / 2)) using 1
      ring
    exact hd.sub hq
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ (fderiv ℝ W) (t • z) z z - A) t := by
    have dW := (hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (t • z)
    let L := ContinuousLinearMap.apply ℝ ℝ z
    have hd : HasDerivAt (fun s : ℝ => fderiv ℝ W (s • z) z)
        (fderiv ℝ (fderiv ℝ W) (t • z) z z) t :=
      L.hasFDerivAt.comp_hasDerivAt t (dW.hasFDerivAt.comp_hasDerivAt t (hline t))
    exact hd.sub (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul A)
  have he : deriv f = g := funext fun t => (hf t).deriv
  have hconv : ConvexOn ℝ Set.univ f := by
    refine convexOn_univ_of_deriv2_nonneg (fun t => (hf t).differentiableAt)
      (by rw [he]; exact fun t => (hg t).differentiableAt) ?_
    intro t
    change 0 ≤ deriv (deriv f) t
    rw [he, (hg t).deriv, shift_second_partial_along hW]
    exact sub_nonneg.mpr (hH (t • z) z)
  have h := hconv.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one (hf 0)
  simp [slope_def_field, f, g, A] at h
  linarith only [h]

/-- Every conditional potential with a positive uniform Hessian bound has a mode. -/
theorem shift_minimizer {W : (X → ℝ) → ℝ} {c : ℝ} (hc : 0 < c) (hW : ContDiff ℝ 2 W)
    (hH : HessianGE c W) : ∃ q, ∀ z, W q ≤ W z := by
  apply hW.continuous.exists_forall_le
  rw [tendsto_atTop]
  intro a
  let D := ‖fderiv ℝ W 0‖
  let R := max 1 (4 * (D + |a - W 0|) / c)
  have hR : ∀ᶠ z : X → ℝ in cocompact (X → ℝ), R ≤ ‖z‖ :=
    (tendsto_norm_cocompact_atTop (E := X → ℝ)).eventually (eventually_ge_atTop R)
  filter_upwards [hR] with z hz
  have hnorm : ‖z‖ ^ 2 ≤ ∑ i, z i ^ 2 := by
    have hs : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hz' : ‖z‖ ≤ √(∑ i, z i ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i))
    nlinarith only [hz', norm_nonneg z, Real.sqrt_nonneg (∑ i, z i ^ 2), Real.sq_sqrt hs]
  have hlin : -(fderiv ℝ W 0 z) ≤ D * ‖z‖ :=
    (neg_le_abs _).trans ((Real.norm_eq_abs _).symm ▸ (fderiv ℝ W 0).le_opNorm z)
  have hsmall : D + |a - W 0| ≤ c / 4 * ‖z‖ := by
    have hh := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hz)
    linarith only [hh]
  have hlarge : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hprod := mul_le_mul_of_nonneg_right hsmall (norm_nonneg z)
  have habs := mul_le_mul_of_nonneg_left hlarge (abs_nonneg (a - W 0))
  have hquad := mul_le_mul_of_nonneg_left hnorm (half_pos hc).le
  have hp := mul_nonneg (half_pos (half_pos hc)).le (sq_nonneg ‖z‖)
  nlinarith only [shift_tangent_lower hW hH z, hlin, hprod, habs, hquad, hp, le_abs_self (a - W 0)]

end Phi44.Proofs
