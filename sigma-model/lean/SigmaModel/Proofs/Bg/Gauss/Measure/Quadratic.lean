module

public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure
import SigmaModel.Proofs.Bg.Gauss.Measure.Density
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# GaussianQuadraticIntegral

Completing the square at L1137–1142 and evaluating using the normalized density.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace SigmaModel.Bg

theorem GaussianQuadraticIntegral.proof : GaussianQuadraticIntegral.Stmt := by
  intro ι _ _ A j hA
  dsimp only
  let m := A⁻¹ *ᵥ j
  let n := (Real.sqrt A.det)⁻¹ * (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2)
  have hn : 0 < n := by
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.2 hA.det_pos))
      (Real.rpow_pos_of_pos (by positivity) _)
  have hm : A *ᵥ m = j := by
    change A *ᵥ (A⁻¹ *ᵥ j) = j
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]
  have hs (x : ι → ℝ) : m ⬝ᵥ (A *ᵥ x) = j ⬝ᵥ x := by
    rw [← dotProduct_transpose_mulVec A x m, hA.isHermitian.isSymm.eq, hm, dotProduct_comm x j]
  let p (x : ι → ℝ) := n⁻¹ * Real.exp (-((x - m) ⬝ᵥ (A *ᵥ (x - m))) / 2)
  have hν : gaussianCoords m A⁻¹ = volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
    have h := GaussianDensity.proof m A⁻¹ hA.inv
    have hd : A⁻¹.det = A.det⁻¹ := by rw [det_nonsing_inv, Ring.inverse_eq_inv]
    simpa only [p, n, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
      hd, Real.sqrt_inv] using h
  have hp : Measurable (fun x => ENNReal.ofReal (p x)) := by
    unfold p dotProduct mulVec
    fun_prop
  have hpn (x : ι → ℝ) : 0 ≤ p x := by
    exact mul_nonneg (inv_nonneg.mpr hn.le) (Real.exp_nonneg _)
  have htop : ∀ᵐ x ∂volume, ENNReal.ofReal (p x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hprob : IsProbabilityMeasure (gaussianCoords m A⁻¹) := by
    unfold gaussianCoords
    infer_instance
  have hi : Integrable p := by
    have h : Integrable (fun _ : ι → ℝ => (1 : ℝ)) (gaussianCoords m A⁻¹) :=
      integrable_const _
    rw [hν] at h
    simpa only [ENNReal.toReal_ofReal (hpn _), smul_eq_mul, mul_one] using
      (integrable_withDensity_iff_integrable_smul' hp htop).mp h
  have he : ∫ x, p x = 1 := by
    have h : ∫ _ : ι → ℝ, (1 : ℝ) ∂gaussianCoords m A⁻¹ = 1 := by simp
    rw [hν, integral_withDensity_eq_integral_toReal_smul hp htop] at h
    simpa only [ENNReal.toReal_ofReal (hpn _), smul_eq_mul, mul_one] using h
  have hform (x : ι → ℝ) :
      Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2 + j ⬝ᵥ x) =
        (n * Real.exp ((j ⬝ᵥ m) / 2)) * p x := by
    have hq : -(x ⬝ᵥ (A *ᵥ x)) / 2 + j ⬝ᵥ x =
        (j ⬝ᵥ m) / 2 - ((x - m) ⬝ᵥ (A *ᵥ (x - m))) / 2 := by
      simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hm, hs]
      rw [dotProduct_comm x j, dotProduct_comm m j]
      ring
    rw [hq, sub_eq_add_neg, Real.exp_add]
    simp only [p, neg_div]
    field_simp
  simp_rw [hform]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he, mul_one]

end SigmaModel.Bg

