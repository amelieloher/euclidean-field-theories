module

public import SigmaModel.Statements.Bg.Sphere.GaussianKernel
public import Mathlib.MeasureTheory.Integral.Prod

/-! # GaussKernel and GaussianJoiningKernel (L2779, L2799, L3220–3239). -/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SigmaModel.Bg

private theorem gaussKernel {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    let γ := stdGaussian (EuclideanSpace ℝ ι)
    let K := fun ξ => gaussianSeamFactor u ξ * gaussianSeamFactor v ξ
    Integrable K γ ∧ (∫ ξ, K ξ ∂γ) = Real.exp (inner ℝ u v) := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  let w := u + v
  have hv : Var[innerSL ℝ w; γ] = ‖w‖ ^ 2 := by
    rw [variance_dual_stdGaussian, innerSL_apply_norm]
  have hm : γ.map (innerSL ℝ w) = gaussianReal 0 (‖w‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, hv]
  have he : mgf (innerSL ℝ w) γ 1 = Real.exp (‖w‖ ^ 2 / 2) := by
    rw [← mgf_id_map (by fun_prop), hm, mgf_id_gaussianReal]
    simp [Real.toNNReal_of_nonneg (sq_nonneg ‖w‖)]
  have hp : 0 < mgf (innerSL ℝ w) γ 1 := he ▸ Real.exp_pos _
  have hi := mgf_pos_iff.mp hp
  simp only [mgf, one_mul] at he
  simp only [one_mul] at hi
  have hf : (fun ξ => gaussianSeamFactor u ξ * gaussianSeamFactor v ξ) =
      fun ξ => Real.exp (-(‖u‖ ^ 2 + ‖v‖ ^ 2) / 2) * Real.exp (innerSL ℝ w ξ) := by
    funext ξ
    simp only [gaussianSeamFactor, ← Real.exp_add, innerSL_apply_apply, w, inner_add_left,
      real_inner_comm ξ u, real_inner_comm ξ v]
    congr 1
    ring
  change Integrable (fun ξ => gaussianSeamFactor u ξ * gaussianSeamFactor v ξ) γ ∧
    (∫ ξ, gaussianSeamFactor u ξ * gaussianSeamFactor v ξ ∂γ) = _
  rw [hf, integral_const_mul, he, ← Real.exp_add, norm_add_sq_real]
  refine ⟨hi.const_mul _, ?_⟩
  congr 1
  ring

theorem GaussKernel.proof : GaussKernel.Stmt := @gaussKernel

theorem GaussianJoiningKernel.proof : GaussianJoiningKernel.Stmt := by
  intro X ι _ _ μ _ B hB
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  let A := fun x ξ => Real.exp (-‖B x‖ ^ 2 / 2) * gaussianSeamFactor (B x) ξ
  have hp (x y : X) : Integrable (fun ξ => A x ξ * A y ξ) γ ∧
      (∫ ξ, A x ξ * A y ξ ∂γ) = Real.exp (-‖B x - B y‖ ^ 2 / 2) := by
    obtain ⟨hi, he⟩ := gaussKernel (B x) (B y)
    simp only [A, mul_mul_mul_comm (Real.exp _) (gaussianSeamFactor _ _)]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, he, ← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
    congr 1
    ring
  have hd (x : X) : (∫ ξ, A x ξ ^ 2 ∂γ) = 1 := by
    simpa [pow_two] using (hp x x).2
  have hB' : Measurable fun p : X × EuclideanSpace ℝ ι => B p.1 := hB.comp measurable_fst
  have hm : Measurable fun p : X × EuclideanSpace ℝ ι => A p.1 p.2 ^ 2 := by
    unfold A gaussianSeamFactor
    fun_prop
  have hi : Integrable (fun p : X × EuclideanSpace ℝ ι => A p.1 p.2 ^ 2) (μ.prod γ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun x => by simpa [pow_two] using (hp x x).1
    · simpa only [Real.norm_of_nonneg (sq_nonneg _), hd] using (integrable_const (μ := μ) (1 : ℝ))
  refine ⟨hp, hi, ?_⟩
  rw [integral_prod _ hi]
  simp [hd]

end SigmaModel.Bg
