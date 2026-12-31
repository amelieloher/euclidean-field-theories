module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Phi44.Proofs.S1314.NoiseScore.Shift
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith

/-! The squared directional score estimate from paper lines 5214–5216. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix RealInnerProductSpace

namespace Phi44.Proofs.NoiseScore

private theorem integral_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by simpa using hg
  have hrpow (a : ℝ) : ‖a‖ ^ (2 : ℝ) = a ^ (2 : ℕ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  have h : ‖∫ x, f x * g x ∂μ‖ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) :=
    (norm_integral_le_integral_norm (fun x => f x * g x)).trans (by
      simpa only [norm_mul, hrpow, ← Real.sqrt_eq_rpow] using
        integral_mul_norm_le_Lp_mul_Lq hpq hf' hg')
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (f x)),
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (g x)), Real.norm_eq_abs, sq_abs] at hh

variable {Y : Type*} [Fintype Y]

private theorem inverse_quadratic_bound [DecidableEq Y] (S : Matrix Y Y ℝ) (hS : S.PosDef)
    (hlower : ∀ w, (1 / 128 : ℝ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w)) (v : Y → ℝ) :
    (S⁻¹ *ᵥ v) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ v)) ≤ 128 * (v ⬝ᵥ v) := by
  let w := S⁻¹ *ᵥ v
  have hv : S *ᵥ w = v := by
    dsimp only [w]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), one_mulVec]
  have hl := hlower w
  rw [hv] at hl ⊢
  have hcs : (w ⬝ᵥ v) ^ 2 ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) := by
    simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v
  have hv0 : 0 ≤ v ⬝ᵥ v := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg v
  by_cases hp : 0 < w ⬝ᵥ v
  · have hh : (w ⬝ᵥ v) ^ 2 ≤ (128 * (w ⬝ᵥ v)) * (v ⬝ᵥ v) :=
      hcs.trans (mul_le_mul_of_nonneg_right (by linarith only [hl]) hv0)
    apply le_of_mul_le_mul_left _ hp
    change (w ⬝ᵥ v) * (w ⬝ᵥ v) ≤ (w ⬝ᵥ v) * (128 * (v ⬝ᵥ v))
    simpa only [pow_two, mul_left_comm, mul_assoc] using hh
  · exact (le_of_not_gt hp).trans (mul_nonneg (by norm_num) hv0)

/-- Real directional derivatives of Gaussian translates have a squared bound by the
second moment of the test times the precision quadratic form. -/
public theorem gaussian_shift_bound [DecidableEq Y] (S : Matrix Y Y ℝ) (hS : S.PosDef)
    (hlower : ∀ w, (1 / 128 : ℝ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w))
    (F : (Y → ℝ) → ℝ) (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x, ‖F x‖ ≤ B) (m : Y → ℝ) :
    ∃ D : (Y → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun t => ∫ x, F (t + WithLp.ofLp x) ∂multivariateGaussian 0 S) D m ∧
        ∀ v, D v ^ 2 ≤ (128 * (v ⬝ᵥ v)) *
          ∫ x, F (m + WithLp.ofLp x) ^ 2 ∂multivariateGaussian 0 S := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ Y) S
  obtain ⟨D, hD, hval⟩ := gaussian_shift_derivative S hS F hF hB hbound m
  have hmap (t : Y → ℝ) :
      ∫ x, F (t + x) ∂ν.map WithLp.ofLp = ∫ x, F (t + WithLp.ofLp x) ∂ν :=
    integral_map (WithLp.measurable_ofLp _ _).aemeasurable
      (hF.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  refine ⟨D, ?_, ?_⟩
  · change HasFDerivAt (fun t => ∫ x, F (t + WithLp.ofLp x) ∂ν) D m
    simpa only [← hmap] using hD
  · intro v
    let w := S⁻¹ *ᵥ v
    let u : EuclideanSpace ℝ Y := WithLp.toLp 2 w
    let f (z : EuclideanSpace ℝ Y) := F (m + WithLp.ofLp z)
    let g (z : EuclideanSpace ℝ Y) := ⟪u, z⟫
    have hg (z : EuclideanSpace ℝ Y) : g z = WithLp.ofLp z ⬝ᵥ w := by
      simp only [g, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u, dotProduct]
    have hfmeas : Measurable f := hF.comp (measurable_const.add (WithLp.measurable_ofLp _ _))
    have hf2 : MemLp f 2 ν := (memLp_top_of_bound hfmeas.aestronglyMeasurable B
      (Eventually.of_forall fun z => hbound (m + WithLp.ofLp z))).mono_exponent le_top
    have hg2 : MemLp g 2 ν := IsGaussian.memLp_dual ν (innerSL ℝ u) _ (by simp)
    have hcov : ∫ z, g z ^ 2 ∂ν = w ⬝ᵥ (S *ᵥ w) := by
      have hh := covarianceBilin_apply (IsGaussian.memLp_two_id (μ := ν)) u u
      rw [covarianceBilin_multivariateGaussian hS.posSemidef] at hh
      simpa only [ν, integral_id_multivariateGaussian', sub_zero, g, pow_two, u, WithLp.ofLp_toLp] using hh.symm
    have hm : Measurable (fun x : Y → ℝ => F (m + x) * (x ⬝ᵥ w)) :=
      (hF.comp (measurable_const.add measurable_id)).mul (by unfold dotProduct; fun_prop)
    rw [hval]
    rw [integral_map (WithLp.measurable_ofLp _ _).aemeasurable hm.aestronglyMeasurable]
    change (∫ z, f z * (WithLp.ofLp z ⬝ᵥ w) ∂ν) ^ 2 ≤ _
    simp_rw [← hg]
    rw [mul_comm (128 * (v ⬝ᵥ v))]
    refine (integral_mul_sq_le hf2 hg2).trans ?_
    rw [hcov]
    exact mul_le_mul_of_nonneg_left (inverse_quadratic_bound S hS hlower v)
      (integral_nonneg fun z => sq_nonneg (f z))

end Phi44.Proofs.NoiseScore
