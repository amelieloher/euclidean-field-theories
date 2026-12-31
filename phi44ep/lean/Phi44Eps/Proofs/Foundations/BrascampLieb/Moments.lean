module

public import Phi44Eps.Proofs.Foundations.BrascampLieb.Scalar
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exponential moments of a uniformly convex energy

If `∂²U ≥ c > 0`, then `U(φ) ≥ U(0) + ∂U(0) φ + (c/2)|φ|²`, and the law `e^{-U}` has all exponential moments
(`paper/phi44eps.tex`, lines 5867, 6507).
-/

open MeasureTheory
open scoped ContDiff

namespace Phi44Eps.Proofs.BrascampLieb

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The Hessian of `W` is at least the number `c` at every field. -/
@[expose] public def HessianGE (c : ℝ) (W : (X → ℝ) → ℝ) : Prop :=
  ∀ φ f : X → ℝ, c * ∑ x, f x ^ 2 ≤ ∑ x, ∑ x', f x * sitePartial x (sitePartial x' W) φ * f x'

/-- The coordinate entries of the second Fréchet derivative. -/
private theorem gibbs_secondPartial {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ 2 W)
    (z : X → ℝ) (i j : X) :
    sitePartial i (sitePartial j W) z =
      fderiv ℝ (fderiv ℝ W) z (Pi.single i 1) (Pi.single j 1) := by
  have hd := (hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z
  let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : X → ℝ)
  have h := (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  exact congrArg (fun D : (X → ℝ) →L[ℝ] ℝ => D (Pi.single i 1)) h

private theorem gibbs_secondDirectional {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ 2 W)
    (z d : X → ℝ) :
    fderiv ℝ (fderiv ℝ W) z d d =
      ∑ i, ∑ j, d i * sitePartial i (sitePartial j W) z * d j := by
  have hd : (∑ i, d i • (Pi.single i 1 : X → ℝ)) = d := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  nth_rw 1 2 [← hd]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum, gibbs_secondPartial hW]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem gibbs_tangentLowerBound {W : (X → ℝ) → ℝ} {c : ℝ}
    (hW : ContDiff ℝ 2 W) (hH : HessianGE c W) (z : X → ℝ) :
    W 0 + fderiv ℝ W 0 z + (c / 2) * (∑ i, z i ^ 2) ≤ W z := by
  let A := c * ∑ i, z i ^ 2
  let f := fun t : ℝ => W (t • z) - A / 2 * t ^ 2
  let g := fun t : ℝ => fderiv ℝ W (t • z) z - A * t
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => s • z) z t := by
    simpa using (hasDerivAt_id t).smul_const z
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    have hd : HasDerivAt (fun s : ℝ => W (s • z)) (fderiv ℝ W (t • z) z) t :=
      (hW.differentiable (by norm_num) (t • z)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have hq : HasDerivAt (fun s : ℝ => A / 2 * s ^ 2) (A * t) t := by
      have ht : A / 2 * (2 * t ^ (2 - 1 : ℕ) * 1) = A * t := by ring
      simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, ht] using
        (((hasDerivAt_id t).pow 2).const_mul (A / 2))
    exact hd.sub hq
  have hg (t : ℝ) :
      HasDerivAt g (fderiv ℝ (fderiv ℝ W) (t • z) z z - A) t := by
    have dW := (hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (t • z)
    let L := ContinuousLinearMap.apply ℝ ℝ z
    have hd : HasDerivAt (fun s : ℝ => fderiv ℝ W (s • z) z)
        (fderiv ℝ (fderiv ℝ W) (t • z) z z) t :=
      L.hasFDerivAt.comp_hasDerivAt t (dW.hasFDerivAt.comp_hasDerivAt t (hline t))
    have hAt : HasDerivAt (fun s : ℝ => A * s) A t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul A
    exact hd.sub hAt
  have he : deriv f = g := funext fun t => (hf t).deriv
  have hconv : ConvexOn ℝ Set.univ f := by
    refine convexOn_univ_of_deriv2_nonneg (fun t => (hf t).differentiableAt)
      (by rw [he]; exact fun t => (hg t).differentiableAt) ?_
    intro t
    change 0 ≤ deriv (deriv f) t
    rw [he, (hg t).deriv, gibbs_secondDirectional hW]
    exact sub_nonneg.mpr (hH (t • z) z)
  have h := hconv.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one (hf 0)
  simp [slope_def_field, f, g, A] at h
  linarith only [h]

private theorem gibbs_weightedIntegrable {W : (X → ℝ) → ℝ} {c : ℝ}
    (hc : 0 < c) (hW : ContDiff ℝ 2 W) (hH : HessianGE c W) (a : ℝ) :
    Integrable (fun z => Real.exp (a * ‖z‖ - W z)) := by
  let B := a + ‖fderiv ℝ W 0‖
  let C := B ^ 2 / c - W 0
  have hG : Integrable (fun z : X → ℝ => Real.exp (-(c / 4) * ∑ i, z i ^ 2)) := by
    simp_rw [Finset.mul_sum, Real.exp_sum]
    exact Integrable.fintype_prod (μ := fun _ : X => volume)
      (fun _ => integrable_exp_neg_mul_sq (show 0 < c / 4 by positivity))
  apply (hG.const_mul (Real.exp C)).mono'
    (Real.continuous_exp.comp ((continuous_norm.const_mul a).sub hW.continuous)).aestronglyMeasurable
  filter_upwards with z
  change ‖Real.exp (a * ‖z‖ - W z)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hnorm : ‖z‖ ^ 2 ≤ ∑ i, z i ^ 2 := by
    have hs : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hz : ‖z‖ ≤ Real.sqrt (∑ i, z i ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i))
    nlinarith only [hz, norm_nonneg z, Real.sqrt_nonneg (∑ i, z i ^ 2), Real.sq_sqrt hs]
  have hlin : -(fderiv ℝ W 0 z) ≤ ‖fderiv ℝ W 0‖ * ‖z‖ :=
    (neg_le_abs _).trans ((Real.norm_eq_abs _).symm ▸ (fderiv ℝ W 0).le_opNorm z)
  have hsq : B * ‖z‖ ≤ B ^ 2 / c + (c / 4) * ‖z‖ ^ 2 := by
    have hmul : (B ^ 2 / c) * c = B ^ 2 := div_mul_cancel₀ _ hc.ne'
    apply le_of_mul_le_mul_right _ hc
    nlinarith only [sq_nonneg (B - c / 2 * ‖z‖), hmul]
  have hquad := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ c / 4 by positivity)
  have hlower := gibbs_tangentLowerBound hW hH z
  dsimp [B, C] at *
  linarith only [hlin, hsq, hquad, hlower]

/-- The law `e^{-W}` of a uniformly convex energy has all exponential moments. -/
public theorem integrable_exp_mul_norm {W : (X → ℝ) → ℝ} {c : ℝ} (hc : 0 < c) (hW : ContDiff ℝ 2 W)
    (hH : HessianGE c W) (a : ℝ) : Integrable (fun z : X → ℝ => Real.exp (a * ‖z‖)) (gibbsMeasure W) := by
  rw [gibbsMeasure, integrable_withDensity_iff_integrable_smul' (by have := hW.continuous; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add, sub_eq_add_neg, add_comm] using
    gibbs_weightedIntegrable hc hW hH a

end Phi44Eps.Proofs.BrascampLieb
