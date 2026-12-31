module

public import SigmaModel.Proofs.Spin.Output.Precision
public import SigmaModel.Proofs.Spin.Output.TiltMoment
import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments

/-! Uniform bound on the Gaussian linear score in SpinOutputRegular, L5214–L5216. -/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix

namespace SigmaModel.SpinOutput

noncomputable section

/-- A continuous linear map corresponding to the transposed block average. -/
def linearSource {X Y : Type} [Fintype X] [Fintype Y] (n : ℕ) (Q : Y → X → ℝ) :
    (Y × Fin n → ℝ) →L[ℝ] (X × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ y : Y, Q y i.1 • ContinuousLinearMap.proj (y, i.2)

theorem linearSource_apply {X Y : Type} [Fintype X] [Fintype Y] (n : ℕ)
    (Q : Y → X → ℝ) (w : Y × Fin n → ℝ) :
    linearSource n Q w = sourceMatrix n Q *ᵥ w := by
  funext ⟨x,i⟩
  rw [sourceMatrix_mulVec]
  simp [linearSource]

theorem linearSource_norm_le {X Y : Type} [Fintype X] [Fintype Y] (n : ℕ)
    (Q : Y → X → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hQ : ∀ x y, ‖Q y x‖ ≤ K) :
    ‖linearSource n Q‖ ≤ (Fintype.card Y : ℝ) * K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [linearSource_apply, sourceMatrix_mulVec]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Y, K * ‖w‖ := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_mul]
      exact mul_le_mul (hQ i.1 y) (norm_le_pi_norm w (y,i.2)) (norm_nonneg _) hK
    _ = _ := by simp [mul_assoc]

theorem mean_norm_le {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (V : Config ((spinAux L r).Grp 1) n)
    {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hpred : ∀ x, ∑ y, ‖D.ops.pred x y‖ ≤ K)
    (hw : ‖(fun i : (spinAux L r).Grp 1 × Fin n => D.coords V i.1 i.2)‖ ≤ B) :
    ‖D.mean V‖ ≤ K * B := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [SpinAuxiliary.mean]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y, ‖D.ops.pred i.1 y‖ * B := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ (y,i.2)).trans hw) (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hpred _) hB

theorem covariance_diag_le {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    {K : ℝ} (hc : ∀ x, ∑ y, ‖D.ops.cov x y‖ ≤ K) (i : (spinAux L r).Grp 0 × Fin n) :
    spinCovCoords n D.ops.cov i i ≤ K := by
  change (if i.2 = i.2 then D.ops.cov i.1 i.1 else 0) ≤ _
  rw [ite_eq_left rfl]
  exact (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun y => ‖D.ops.cov i.1 y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i.1)).trans (hc _))

/-- The tilted expectation of an affine norm majorant is controlled by the Gaussian moment. -/
theorem affine_score_bound {I : Type} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ)
    (hW : Measurable W) (hsmall : ∀ z, |W z| ≤ 1)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (N : ℝ) (hN : (∫ z, ‖z‖ ∂Bg.gaussianCoords m C) ≤ N) :
    spinChartPredict C m W (fun z => A + B * ‖z‖) ≤ Real.exp 2 * (A + B * N) := by
  let μ := Bg.gaussianCoords m C
  have hi : Integrable (fun z : I → ℝ => ‖z‖) μ := IsGaussian.integrable_id.norm
  have hF : Integrable (fun z => A + B * ‖z‖) μ :=
    (integrable_const A).add (hi.const_mul B)
  have h := tilt_integral_bound μ W _ hW hsmall hF (fun z => by positivity)
  refine h.trans ?_
  rw [integral_add (integrable_const _) (hi.const_mul B), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  gcongr

end

end SigmaModel.SpinOutput
