module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Phi44.Proofs.S1314.NoiseScore.Tilt
import Phi44.Proofs.S7.Entry.Gaussian
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-! The derivative of translation of a nondegenerate Gaussian law, as in
the score formula at paper line 5214. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace Phi44.Proofs.NoiseScore

variable {Y : Type*} [Fintype Y]

private noncomputable def scoreMap (P : Matrix Y Y ℝ) :
    (Y → ℝ) →L[ℝ] ((Y → ℝ) →L[ℝ] ℝ) :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => ℝ) i).smulRight
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => ℝ) i).comp
      P.mulVecLin.toContinuousLinearMap)

private theorem scoreMap_apply (P : Matrix Y Y ℝ) (x v : Y → ℝ) :
    scoreMap P x v = x ⬝ᵥ (P *ᵥ v) := by
  simp only [scoreMap, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, dotProduct]

variable [DecidableEq Y]

private theorem shift_integral (S : Matrix Y Y ℝ) (hS : S.PosDef) (F : (Y → ℝ) → ℝ)
    (t : Y → ℝ) :
    (∫ x, F (t + x) ∂(multivariateGaussian 0 S).map WithLp.ofLp) =
      Real.exp (-(t ⬝ᵥ (S⁻¹ *ᵥ t)) / 2) *
        ∫ x, Real.exp (x ⬝ᵥ (S⁻¹ *ᵥ t)) * F x ∂(multivariateGaussian 0 S).map WithLp.ofLp := by
  obtain ⟨c, hc, hμ⟩ := Entry.gaussian_density hS
  have hsymm : (S⁻¹)ᵀ = S⁻¹ := Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian
  have hcross (x : Y → ℝ) : t ⬝ᵥ (S⁻¹ *ᵥ x) = x ⬝ᵥ (S⁻¹ *ᵥ t) := by
    rw [← hsymm, dotProduct_transpose_mulVec, hsymm]
  let q (x : Y → ℝ) := c * Real.exp (-(x ⬝ᵥ (S⁻¹ *ᵥ x)) / 2)
  have hq : Measurable (fun x => ENNReal.ofReal (q x)) := by
    unfold q dotProduct mulVec
    fun_prop
  have hq_lt : ∀ᵐ x ∂(volume : Measure (Y → ℝ)), ENNReal.ofReal (q x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hq_nn (x : Y → ℝ) : 0 ≤ q x := mul_nonneg hc.le (Real.exp_nonneg _)
  rw [hμ]
  change (∫ x, F (t + x) ∂volume.withDensity (fun x => ENNReal.ofReal (q x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hq hq_lt, integral_withDensity_eq_integral_toReal_smul hq hq_lt,
    ← integral_const_mul]
  simp only [ENNReal.toReal_ofReal (hq_nn _), smul_eq_mul]
  calc
    _ = ∫ x, q (x - t) * F x := by
      let g (x : Y → ℝ) := q (x - t) * F x
      simpa only [g, add_comm t, add_sub_cancel_right] using
        (integral_add_left_eq_self (μ := volume) g t)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      have he : -((x - t) ⬝ᵥ (S⁻¹ *ᵥ (x - t))) / 2 =
          -(t ⬝ᵥ (S⁻¹ *ᵥ t)) / 2 + (-(x ⬝ᵥ (S⁻¹ *ᵥ x)) / 2 + x ⬝ᵥ (S⁻¹ *ᵥ t)) := by
        rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross]
        ring
      dsimp only [q]
      rw [he, Real.exp_add, Real.exp_add]
      ring

/-- Gaussian translates are differentiable against bounded measurable tests, with the
directional derivative given by the score paired with the test. -/
public theorem gaussian_shift_derivative (S : Matrix Y Y ℝ) (hS : S.PosDef)
    (F : (Y → ℝ) → ℝ) (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x, ‖F x‖ ≤ B) (m : Y → ℝ) :
    ∃ D : (Y → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun t => ∫ x, F (t + x) ∂(multivariateGaussian 0 S).map WithLp.ofLp) D m ∧
        ∀ v, D v = ∫ x, F (m + x) * (x ⬝ᵥ (S⁻¹ *ᵥ v)) ∂(multivariateGaussian 0 S).map WithLp.ofLp := by
  let μ := (multivariateGaussian 0 S).map WithLp.ofLp
  have : IsGaussian μ := by
    change IsGaussian ((multivariateGaussian 0 S).map (PiLp.continuousLinearEquiv 2 ℝ _))
    infer_instance
  let L := scoreMap S⁻¹
  let G (x : Y → ℝ) := F (m + x)
  obtain ⟨D, hD, hval⟩ := linear_tilt_derivative μ L G (hF.comp (by fun_prop)) hB
    (fun x => hbound (m + x))
  have hquad : HasFDerivAt (fun t : Y → ℝ => -(t ⬝ᵥ (S⁻¹ *ᵥ t)) / 2) (0 : (Y → ℝ) →L[ℝ] ℝ) 0 := by
    have hh := L.hasFDerivAt (x := (0 : Y → ℝ)) |>.clm_apply
      ((ContinuousLinearMap.id ℝ (Y → ℝ)).hasFDerivAt (x := 0))
    simpa [L, scoreMap_apply, div_eq_mul_inv] using hh.neg.mul_const ((2 : ℝ)⁻¹)
  have hz : HasFDerivAt (fun t : Y → ℝ => ∫ x, G (t + x) ∂μ) D 0 := by
    have hh := hquad.exp.mul hD
    convert hh using 1
    · funext t
      rw [shift_integral S hS]
      simp only [μ, L, scoreMap_apply, Pi.mul_apply]
    · simp
  refine ⟨D, ?_, ?_⟩
  · let k (t : Y → ℝ) := t - m
    have hk : HasFDerivAt k (ContinuousLinearMap.id ℝ (Y → ℝ)) m :=
      (ContinuousLinearMap.id ℝ (Y → ℝ)).hasFDerivAt.sub_const m
    have hz' : HasFDerivAt (fun t : Y → ℝ => ∫ x, G (t + x) ∂μ) D (k m) := by
      simpa only [k, sub_self] using hz
    have hh := hz'.comp m hk
    have hkG (t x : Y → ℝ) : G (k t + x) = F (t + x) := by
      dsimp only [G, k]
      rw [← add_assoc, add_comm m, sub_add_cancel]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, hkG] using hh
  · simpa only [μ, G, L, scoreMap_apply] using hval

end Phi44.Proofs.NoiseScore
