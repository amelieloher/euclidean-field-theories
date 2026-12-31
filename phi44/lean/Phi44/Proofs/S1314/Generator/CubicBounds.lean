module

public import Phi44.Proofs.S1314.Generator.LiftedCubic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Dissipativity and polynomial bounds for the cubic drift in the finite box. -/

noncomputable section

open scoped ContDiff InnerProductSpace

namespace Phi44.Proofs.Generator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

private theorem fderiv_cubicDrift (L : E →L[ℝ] E) (p : ι → E →L[ℝ] ℝ)
    (v : ι → E) (x : E) :
    fderiv ℝ (cubicDrift L p v) x = L + ∑ i, (3 * p i x ^ 2) • (p i).smulRight (v i) := by
  have H := L.hasFDerivAt.add (HasFDerivAt.sum (u := Finset.univ) fun i _ =>
    (((p i).hasFDerivAt (x := x)).pow 3).smul_const (v i))
  have hfun : (⇑L + ∑ i, fun y => p i y ^ 3 • v i) = cubicDrift L p v := by
    funext y
    simp [cubicDrift, Finset.sum_apply]
  rw [← hfun]
  refine H.fderiv.trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ext u
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, nsmul_eq_mul]
  norm_num
  rw [mul_smul]

private theorem fderiv_fderiv_cubicDrift_apply (L : E →L[ℝ] E)
    (p : ι → E →L[ℝ] ℝ) (v : ι → E) (x y z : E) :
    fderiv ℝ (fderiv ℝ (cubicDrift L p v)) x y z =
      ∑ i, (6 * p i x * p i y * p i z) • v i := by
  let q (i : ι) := (p i).smulRight (v i)
  rw [show fderiv ℝ (cubicDrift L p v) = fun a => L + ∑ i, (3 * p i a ^ 2) • q i
    from funext (fderiv_cubicDrift L p v)]
  have H := (HasFDerivAt.sum (u := Finset.univ) fun i _ =>
    ((((p i).hasFDerivAt (x := x)).pow 2).const_mul 3).smul_const (q i)).const_add L
  have H' := H.fderiv
  simp only [Finset.sum_apply] at H'
  rw [H']
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, nsmul_eq_mul, q]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_smul]
  apply congrArg (fun r : ℝ => r • v i)
  norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  ring

/-- A cubic polynomial has a second derivative bounded by a constant times the state norm. -/
public theorem cubic_second_derivative_bound (L : E →L[ℝ] E)
    (p : ι → E →L[ℝ] ℝ) (v : ι → E) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (cubicDrift L p v)) x‖ ≤
      (∑ i, 6 * ‖p i‖ ^ 3 * ‖v i‖) * ‖x‖ := by
  classical
  have hc : ∀ i, 0 ≤ (6 : ℝ) * ‖p i‖ ^ 3 * ‖v i‖ := fun _ => by positivity
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg (Finset.sum_nonneg fun i _ => hc i) (norm_nonneg _))
  intro y z
  rw [fderiv_fderiv_cubicDrift_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simp only [norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  calc
    _ ≤ 6 * (‖p i‖ * ‖x‖) * (‖p i‖ * ‖y‖) * (‖p i‖ * ‖z‖) * ‖v i‖ := by
      gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

/-- The state norm of a cubic drift is bounded by an affine combination of the
first and third powers of the state norm. -/
public theorem cubic_drift_bound (L : E →L[ℝ] E) (p : ι → E →L[ℝ] ℝ)
    (v : ι → E) (x : E) :
    ‖cubicDrift L p v x‖ ≤ ‖L‖ * ‖x‖ + (∑ i, ‖p i‖ ^ 3 * ‖v i‖) * ‖x‖ ^ 3 := by
  unfold cubicDrift
  refine (norm_add_le _ _).trans (add_le_add (L.le_opNorm _) ((norm_sum_le _ _).trans ?_))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, norm_pow]
  calc
    _ ≤ (‖p i‖ * ‖x‖) ^ 3 * ‖v i‖ := by gcongr; exact (p i).le_opNorm _
    _ = _ := by ring

/-- The coordinatewise negative cubic contributes a nonpositive quadratic form
to the derivative of the drift. -/
public theorem cubic_one_sided_derivative (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (g : ℝ) (hg : 0 ≤ g) (x y : EuclideanSpace ℝ ι) :
    ⟪y, fderiv ℝ (cubicDrift L (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => ℝ))
      (fun i => -g • EuclideanSpace.basisFun ι ℝ i)) x y⟫_ℝ ≤ ‖L‖ * ‖y‖ ^ 2 := by
  rw [fderiv_cubicDrift, add_apply, sum_apply, inner_add_right, inner_sum]
  have hL : ⟪y, L y⟫_ℝ ≤ ‖L‖ * ‖y‖ ^ 2 :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (L.le_opNorm y) (norm_nonneg y)).trans_eq (by ring))
  refine (add_le_add hL (Finset.sum_nonpos fun i _ => ?_)).trans_eq (add_zero _)
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, inner_smul_right, EuclideanSpace.inner_basisFun_real]
  have h : 0 ≤ 3 * x i ^ 2 * g * (y i) ^ 2 := by positivity
  apply le_of_eq_of_le _ (neg_nonpos.mpr h)
  ring

end Phi44.Proofs.Generator
