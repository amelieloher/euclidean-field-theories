module

public import Phi44.Proofs.S12.Average.Variance
public import Phi44.Proofs.S12.Average.ScoreBound
import Phi44.Proofs.S12.Lift.Sobolev
import Phi44.Proofs.S7b.Gibbs.Moments

/-!
# Applying Brascamp–Lieb to the observation score

The directional score variance appearing in Step 3 (paper line 4254)
is bounded by the squared norm of the coefficients of the linear test.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs.Average

private theorem linear_exp_memLp {X : Type} [Fintype X] {μ : Measure (X → ℝ)}
    (he : Integrable (fun z => Real.exp (2 * ‖z‖)) μ)
    (L : (X → ℝ) →L[ℝ] ℝ) : MemLp L 2 μ := by
  have h : MemLp (fun z : X → ℝ => Real.exp ‖z‖) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm
      continuous_norm.rexp.aestronglyMeasurable).2 ?_
    convert he using 1
    funext z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, pow_two, ← Real.exp_add, two_mul]
  exact (h.const_mul ‖L‖).mono' L.continuous.aestronglyMeasurable (ae_of_all _ fun z =>
    (L.le_opNorm z).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (norm_nonneg _)))

/-- The variance form of Brascamp–Lieb for a real linear test, with its
gradient evaluated at the coordinate basis. -/
public theorem linear_score_variance_le (hBL : BrascampLieb.Stmt)
    {X : Type} [Fintype X] [DecidableEq X] {W : (X → ℝ) → ℝ} {a : ℝ}
    (ha : 0 < a) (hW : ContDiff ℝ 2 W) (hH : HessianGE a W) (L : (X → ℝ) →L[ℝ] ℝ) :
    variance L (gibbsLaw W) ≤ a⁻¹ * ∑ i, (L (Pi.single i 1)) ^ 2 := by
  obtain ⟨hd, hp, he⟩ := gibbsLawExpMoments X W a ha hW hH
  let μ := gibbsLaw W
  let : IsProbabilityMeasure μ := hp
  let F (z : X → ℝ) : ℂ := L z
  have hL : MemLp L 2 μ := linear_exp_memLp (he 2) L
  have hF : MemLp F 2 μ := Complex.ofRealCLM.comp_memLp' hL
  have hder (i : X) (z : X → ℝ) : partialAt F i z = (L (Pi.single i 1) : ℂ) := by
    change (fderiv ℝ (Complex.ofRealCLM.comp L) z) (Pi.single i 1) = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  have hdF : ∀ i, MemLp (partialAt F i) 2 μ := fun i =>
    (funext (hder i)).symm ▸ memLp_const _
  have hWeak := Lift.weakGradOfDifferentiable hW.continuous hd
    (Complex.ofRealCLM.comp L).differentiable hF hdF
  have hvar : varianceC μ F = variance L μ := by
    unfold varianceC
    rw [variance_eq_integral hL.aemeasurable]
    have hi : (∫ y, F y ∂μ) = ((∫ y, L y ∂μ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hL.integrable (by norm_num))
    rw [hi]
    simp only [F, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h := weak_poincare hBL ha hW hH hWeak
  change varianceC μ F ≤ a⁻¹ * ∑ i, ∫ z, ‖partialAt F i z‖ ^ 2 ∂μ at h
  simp only [hder, Complex.norm_real, Real.norm_eq_abs, sq_abs, integral_const, probReal_univ, one_smul,
    hvar] at h
  exact h

end Phi44.Proofs.Average
