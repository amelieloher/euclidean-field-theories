module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Differentiating a Gaussian mixture density

Tweedie's formula in Proposition 12.3, paper line 4054. The tilted law
is the posterior obtained by normalizing the Gaussian likelihood.
-/

open Filter MeasureTheory Matrix
open scoped Matrix

namespace Phi44.Proofs.Transfers

variable {I X : Type*} [Fintype I] [MeasurableSpace X]

/-- Log likelihood, up to the field-independent Gaussian normalization. -/
@[expose] public noncomputable def gaussianLogLikelihood (P : Matrix I I ℝ)
    (z y : I → ℝ) : ℝ := -(z - y) ⬝ᵥ (P *ᵥ (z - y)) / 2

private theorem abs_score_exp_le (P : Matrix I I ℝ) (hP : P.PosDef) (u v : I → ℝ) :
    |(v ⬝ᵥ (P *ᵥ u)) * Real.exp (-(u ⬝ᵥ (P *ᵥ u)) / 2)| ≤
      Real.sqrt (v ⬝ᵥ (P *ᵥ v)) := by
  let a := v ⬝ᵥ (P *ᵥ v)
  let q := u ⬝ᵥ (P *ᵥ u)
  have ha : 0 ≤ a := by simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg v
  have hq : 0 ≤ q := by simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg u
  have hb : (v ⬝ᵥ (P *ᵥ u)) ^ 2 ≤ a * q := by
    simpa only [star_trivial, sq, a, q] using hP.star_dotProduct_mulVec_mul_le v u
  have he : q * Real.exp (-q) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg a)).mp
  rw [sq_abs, Real.sq_sqrt ha, mul_pow, ← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (-q / 2) = -q by ring]
  exact (mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _)).trans (by
    rw [mul_assoc]
    exact mul_le_of_le_one_right ha he)

private theorem measurable_logLikelihood (P : Matrix I I ℝ) (z : I → ℝ)
    {A : X → I → ℝ} (hA : Measurable A) :
    Measurable (fun x => gaussianLogLikelihood P z (A x)) := by
  unfold gaussianLogLikelihood dotProduct mulVec
  fun_prop

private theorem gaussianLikelihood_deriv (P : Matrix I I ℝ) (hP : P.PosDef)
    (z v y : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (gaussianLogLikelihood P (z + s • v) y))
      (-(v ⬝ᵥ (P *ᵥ (z + t • v - y))) * Real.exp (gaussianLogLikelihood P (z + t • v) y)) t := by
  have hsym (x : I → ℝ) : x ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ x) := by
    simpa only [star_trivial] using hP.isHermitian.star_dotProduct_mulVec_comm x v
  let r := z - y
  have hquad (s : ℝ) : gaussianLogLikelihood P (z + s • v) y =
      -((r ⬝ᵥ (P *ᵥ r)) + 2 * s * (v ⬝ᵥ (P *ᵥ r)) + s ^ 2 * (v ⬝ᵥ (P *ᵥ v))) / 2 := by
    rw [gaussianLogLikelihood, show z + s • v - y = r + s • v by
      dsimp [r]; abel]
    simp only [mulVec_add, mulVec_smul, neg_dotProduct, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym r]
    ring
  simp_rw [hquad]
  convert (((((hasDerivAt_id t).const_mul 2).mul_const (v ⬝ᵥ (P *ᵥ r))).const_add
    (r ⬝ᵥ (P *ᵥ r))).add (((hasDerivAt_id t).pow 2).mul_const (v ⬝ᵥ (P *ᵥ v)))).neg.div_const 2 |>.exp
      using 1
  · funext s
    simp
  · rw [show z + t • v - y = r + t • v by dsimp [r]; abel, mulVec_add, mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    simp only [id_eq, Pi.add_def, Pi.pow_apply, Pi.neg_apply]
    ring_nf

private theorem integrable_likelihood (μ : Measure X) [IsProbabilityMeasure μ]
    (P : Matrix I I ℝ) (hP : P.PosDef) (A : X → I → ℝ) (hA : Measurable A) (z : I → ℝ) :
    Integrable (fun x => Real.exp (gaussianLogLikelihood P z (A x))) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_logLikelihood P z hA).exp.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  have hq : 0 ≤ (z - A x) ⬝ᵥ (P *ᵥ (z - A x)) := by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (z - A x)
  simp only [gaussianLogLikelihood, neg_dotProduct]
  linarith

/-- The directional derivative of the negative log mixture is the posterior mean
of the directional Gaussian score. This is the identity in line 4054 before
multiplication by the covariance. -/
public theorem tweedie_directional (μ : Measure X) [IsProbabilityMeasure μ]
    (P : Matrix I I ℝ) (hP : P.PosDef) (A : X → I → ℝ) (hA : Measurable A)
    (z v : I → ℝ) :
    let k (y : I → ℝ) (x : X) := gaussianLogLikelihood P y (A x)
    Integrable (fun x => v ⬝ᵥ (P *ᵥ (z - A x))) (μ.tilted (k z)) ∧
    HasDerivAt (fun t : ℝ => -Real.log (∫ x, Real.exp (k (z + t • v) x) ∂μ))
      (∫ x, v ⬝ᵥ (P *ᵥ (z - A x)) ∂μ.tilted (k z)) 0 := by
  dsimp only
  let D (t : ℝ) (x : X) :=
    -(v ⬝ᵥ (P *ᵥ (z + t • v - A x))) * Real.exp (gaussianLogLikelihood P (z + t • v) (A x))
  have hi : ∀ t : ℝ, Integrable (fun x => Real.exp (gaussianLogLikelihood P (z + t • v) (A x))) μ :=
    fun t => integrable_likelihood μ P hP A hA _
  have hmD : Measurable (D 0) := by
    dsimp only [D]
    refine Measurable.mul ?_ (measurable_logLikelihood P _ hA).exp
    unfold dotProduct mulVec
    fun_prop
  have hb (t : ℝ) (x : X) : ‖D t x‖ ≤ Real.sqrt (v ⬝ᵥ (P *ᵥ v)) := by
    simp only [D, Real.norm_eq_abs, neg_mul, abs_neg, gaussianLogLikelihood, neg_dotProduct]
    exact abs_score_exp_le P hP _ _
  obtain ⟨hDi, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (x₀ := (0 : ℝ)) (by simp) (Eventually.of_forall fun t => (hi t).1)
    (hi 0) hmD.aestronglyMeasurable (Eventually.of_forall fun x t _ => hb t x)
    (integrable_const _) (Eventually.of_forall fun x t _ => gaussianLikelihood_deriv P hP z v (A x) t)
  have h0 : ∫ x, Real.exp (gaussianLogLikelihood P z (A x)) ∂μ ≠ 0 :=
    (integral_exp_pos (integrable_likelihood μ P hP A hA z)).ne'
  have h0' : ∫ x, Real.exp (gaussianLogLikelihood P (z + (0 : ℝ) • v) (A x)) ∂μ ≠ 0 := by
    simpa only [zero_smul, add_zero] using h0
  have hder := (hd.log h0').neg
  let p := ∫ x, Real.exp (gaussianLogLikelihood P z (A x)) ∂μ
  have hscore : Integrable (fun x => Real.exp (gaussianLogLikelihood P z (A x)) *
        (v ⬝ᵥ (P *ᵥ (z - A x)))) μ := by
    convert hDi.neg using 1
    funext x
    simp only [D, zero_smul, add_zero, Pi.neg_apply, neg_mul, neg_neg, mul_comm]
  have hpost : Integrable (fun x => v ⬝ᵥ (P *ᵥ (z - A x)))
      (μ.tilted (gaussianLogLikelihood P z ∘ A)) :=
    (integrable_tilted_iff (integrable_likelihood μ P hP A hA z) _).mpr hscore
  have he :
      (∫ x, v ⬝ᵥ (P *ᵥ (z - A x)) ∂μ.tilted (gaussianLogLikelihood P z ∘ A)) =
        -(∫ x, D 0 x ∂μ) / p := by
    rw [integral_tilted]
    simp only [smul_eq_mul, Function.comp_apply, D, zero_smul, add_zero, neg_mul, integral_neg,
      neg_neg]
    simp_rw [div_mul_eq_mul_div, integral_div]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  refine ⟨hpost, ?_⟩
  change HasDerivAt _ (∫ x, v ⬝ᵥ (P *ᵥ (z - A x)) ∂μ.tilted (gaussianLogLikelihood P z ∘ A)) (0 : ℝ)
  rw [he]
  simpa only [Pi.neg_def, zero_smul, add_zero, neg_div, p] using hder

/-- The covariance times the score of the observed density equals
the posterior mean of observation minus Gaussian center. -/
public theorem tweedie (μ : Measure X) [IsProbabilityMeasure μ] [DecidableEq I]
    (S : Matrix I I ℝ) (hS : S.PosDef) (A : X → I → ℝ) (hA : Measurable A)
    (H : (I → ℝ) → ℝ) (hH : Differentiable ℝ H) {c : ℝ} (hc : 0 < c)
    (hpdf : ∀ z, (∫ x, Real.exp (gaussianLogLikelihood S⁻¹ z (A x)) ∂μ) = c * Real.exp (-H z))
    (z : I → ℝ) (i : I) :
    let posterior := μ.tilted (gaussianLogLikelihood S⁻¹ z ∘ A)
    Integrable (fun x => z i - A x i) posterior ∧
      (∫ x, (z i - A x i) ∂posterior) =
        (S *ᵥ (fun j => fderiv ℝ H z (Pi.single j 1))) i := by
  dsimp only
  let v : I → ℝ := S *ᵥ Pi.single i 1
  have hsym : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hv (r : I → ℝ) : v ⬝ᵥ (S⁻¹ *ᵥ r) = r i := by
    change (S *ᵥ Pi.single i 1) ⬝ᵥ (S⁻¹ *ᵥ r) = r i
    rw [show S *ᵥ Pi.single i 1 = Sᵀ *ᵥ Pi.single i 1 by rw [hsym],
      dotProduct_comm (Sᵀ *ᵥ Pi.single i 1), dotProduct_transpose_mulVec, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), one_mulVec,
      single_dotProduct, one_mul]
  obtain ⟨hi, hd⟩ := tweedie_directional μ _ hS.inv A hA z v
  dsimp only at hi hd
  simp_rw [hv, Pi.sub_apply] at hi hd
  refine ⟨hi, ?_⟩
  have hf (t : ℝ) :
      -Real.log (∫ x, Real.exp (gaussianLogLikelihood S⁻¹ (z + t • v) (A x)) ∂μ) =
        H (z + t • v) - Real.log c := by
    rw [hpdf, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  simp_rw [hf] at hd
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hcomp := ((hH z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
    (by simp only [zero_smul, add_zero])).sub_const (Real.log c)
  change (∫ x, (z i - A x i) ∂μ.tilted (fun x => gaussianLogLikelihood S⁻¹ z (A x))) = _
  rw [hd.unique hcomp]
  have hdecomp : v = ∑ j : I, S i j • Pi.single j (1 : ℝ) := by
    ext j
    rw [Finset.sum_apply]
    have hji : S j i = S i j := congrFun (congrFun hsym i) j
    simp [v, Pi.single_apply, hji]
  rw [hdecomp, map_sum]
  simp only [map_smul, mulVec, dotProduct, smul_eq_mul]

end Phi44.Proofs.Transfers
