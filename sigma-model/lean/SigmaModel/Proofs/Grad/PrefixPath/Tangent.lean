module

public import SigmaModel.Defs.Grad.Cost
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Directional derivatives along tangent velocities (P2:L3633–3636)

A tangent velocity supported on a finite set of spins costs at most its number of sites,
times its squared speed, times the sum of the squared site derivatives. These are the
general facts behind `GradPrefixPathCost`.
-/

public section

namespace SigmaModel.GradPrefixPathCost

open Compact Grad

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- A derivative in one tangent direction at one site is bounded by the site derivative. -/
theorem sq_derivative_single_le (g : Config X n → ℝ) (q : Config X n) (x : X)
    (v : Amb n) (hv : inner ℝ (q x : Amb n) v = 0) :
    (derivative g q (Pi.single x v)) ^ 2 ≤ ‖v‖ ^ 2 * siteDerivativeSq g q x := by
  let L : Amb n →L[ℝ] ℝ :=
    (derivative g q).comp (ContinuousLinearMap.single ℝ (fun _ : X => Amb n) x)
  have hL (u : Amb n) : derivative g q (Pi.single x u) = L u := rfl
  let e : Fin n → Amb n := fun j => EuclideanSpace.single j 1
  have he : v = ∑ j, v j • e j := by
    simpa [e, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  have hp : ∑ j, v j • Bg.spinProj (q x : Amb n) (e j) = v := by
    simp only [Bg.spinProj, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have h0 : ∑ j, v j * inner ℝ (q x : Amb n) (e j) = 0 := by
      rw [← hv]
      conv_rhs => rw [he]
      simp only [inner_sum, real_inner_smul_right]
    rw [h0, zero_smul, sub_zero, ← he]
  have hsum : L v = ∑ j, v j * L (Bg.spinProj (q x : Amb n) (e j)) := by
    conv_lhs => rw [← hp]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hL, hsum, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The derivative in a tangent velocity supported on `S` with speed at most `K`. -/
theorem sq_derivative_le (g : Config X n → ℝ) (q : Config X n) (w : X → Amb n)
    (S : Finset X) (K : ℝ) (htan : ∀ x, inner ℝ (q x : Amb n) (w x) = 0)
    (hout : ∀ x ∉ S, w x = 0) (hspeed : ∀ x ∈ S, ‖w x‖ ≤ K) :
    (derivative g q w) ^ 2 ≤ S.card * K ^ 2 * ∑ x ∈ S, siteDerivativeSq g q x := by
  have hw : w = ∑ x ∈ S, Pi.single x (w x) := by
    funext y
    rw [Finset.sum_apply, Finset.sum_pi_single]
    split_ifs with h
    · rfl
    · exact hout y h
  have hd : derivative g q w = ∑ x ∈ S, derivative g q (Pi.single x (w x)) := by
    conv_lhs => rw [hw]
    exact map_sum _ _ _
  rw [hd, mul_assoc, Finset.mul_sum]
  refine sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => ?_) (Nat.cast_nonneg _))
  refine (sq_derivative_single_le g q x (w x) (htan x)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hspeed x hx) 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The complex version, for the derivative of the normalized extension. -/
theorem sq_norm_fderiv_le (f : Config X n → ℂ) (q : Config X n)
    (hf : DifferentiableAt ℝ (normalizedExtension f) (Bg.ambientConfig q))
    (w : X → Amb n) (S : Finset X) (K : ℝ)
    (htan : ∀ x, inner ℝ (q x : Amb n) (w x) = 0)
    (hout : ∀ x ∉ S, w x = 0) (hspeed : ∀ x ∈ S, ‖w x‖ ≤ K) :
    ‖fderiv ℝ (normalizedExtension f) (Bg.ambientConfig q) w‖ ^ 2 ≤
      S.card * K ^ 2 * ∑ x ∈ S, complexSiteSq f q x := by
  have hcomp (A : ℂ →L[ℝ] ℝ) :
      derivative (fun p => A (f p)) q w =
        A (fderiv ℝ (normalizedExtension f) (Bg.ambientConfig q) w) := by
    have he : normalizedExtension (fun p => A (f p)) = A ∘ normalizedExtension f := by
      funext v
      unfold normalizedExtension
      simp only [Function.comp_apply]
      split_ifs <;> simp
    unfold derivative
    rw [he, fderiv_comp _ A.differentiableAt hf, ContinuousLinearMap.fderiv]
    rfl
  have hre := sq_derivative_le (fun p => (f p).re) q w S K htan hout hspeed
  have him := sq_derivative_le (fun p => (f p).im) q w S K htan hout hspeed
  have hre' : derivative (fun p => (f p).re) q w =
      (fderiv ℝ (normalizedExtension f) (Bg.ambientConfig q) w).re := hcomp Complex.reCLM
  have him' : derivative (fun p => (f p).im) q w =
      (fderiv ℝ (normalizedExtension f) (Bg.ambientConfig q) w).im := hcomp Complex.imCLM
  rw [hre'] at hre
  rw [him'] at him
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  unfold complexSiteSq
  rw [Finset.sum_add_distrib, mul_add]
  exact add_le_add hre him

/-- The squared site derivative is a measurable function of the field. -/
theorem measurable_complexSiteSq (f : Config X n → ℂ) (x : X) :
    Measurable fun q => complexSiteSq f q x := by
  have h (g : Config X n → ℝ) : Measurable fun q => siteDerivativeSq g q x := by
    unfold siteDerivativeSq derivative
    refine Finset.measurable_sum _ fun j _ => Measurable.pow_const ?_ 2
    have hamb : Measurable fun q : Config X n => Bg.ambientConfig q :=
      Measurable.of_eval fun y => measurable_subtype_coe.comp (measurable_pi_apply y)
    have hd : Measurable fun q : Config X n =>
        fderiv ℝ (normalizedExtension g) (Bg.ambientConfig q) :=
      (measurable_fderiv ℝ (normalizedExtension g)).comp hamb
    have hv : Measurable fun q : Config X n =>
        (Pi.single x (Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1)) : X → Amb n) := by
      have hc : Continuous fun e : Amb n => Bg.spinProj e (EuclideanSpace.single j 1) := by
        unfold Bg.spinProj
        fun_prop
      exact (continuous_single x).measurable.comp
        (hc.measurable.comp (measurable_subtype_coe.comp (measurable_pi_apply x)))
    exact isBoundedBilinearMap_apply.continuous.measurable.comp (hd.prodMk hv)
  unfold complexSiteSq
  exact (h _).add (h _)

theorem complexSiteSq_nonneg (f : Config X n → ℂ) (q : Config X n) (x : X) :
    0 ≤ complexSiteSq f q x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end SigmaModel.GradPrefixPathCost
