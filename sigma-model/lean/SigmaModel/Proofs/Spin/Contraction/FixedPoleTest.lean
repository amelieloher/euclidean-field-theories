module

public import SigmaModel.Proofs.Spin.Contraction.ChartChords
public import SigmaModel.Proofs.Spin.Contraction.FixedPole
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Source regularity for fixed-pole differentiation

L3338 and L3456. A smooth ambient source composed with the clipped graph
has bounded values and first derivatives on the entire Gaussian space.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory Bg
open scoped NNReal

/-- The fixed-pole chart has a globally bounded differential at fixed data. -/
theorem chart_field_lipschitz {X : Type} [Fintype X] {n : ℕ} (e : Sph n)
    {g σ : ℝ} (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) ≤ 1 / 2) :
    ∃ B : ℝ≥0, LipschitzWith B
      (fun z : X × Fin n → ℝ => ambientConfig (spinChartReadAmbient e g σ z)) := by
  obtain ⟨C, hC, hc⟩ := chart_chord_le (n := n)
  let B : ℝ≥0 := ⟨C * |g| * Fintype.card (Fin n), by positivity⟩
  refine ⟨B, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
  simp only [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (B : ℝ) * ‖z - z'‖)).2
  intro x
  let a : Amb n := WithLp.toLp 2 fun j => z (x, j)
  let b : Amb n := WithLp.toLp 2 fun j => z' (x, j)
  have H : ‖a - b‖ ≤ (Fintype.card (Fin n) : ℝ) * ‖z - z'‖ := by
    let E := EuclideanSpace.basisFun (Fin n) ℝ
    have he : a - b = ∑ j, (z (x,j) - z' (x,j)) • E j := by
      symm
      exact E.sum_repr (a - b)
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, ‖z - z'‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul, E.orthonormal.norm_eq_one, mul_one]
        exact norm_le_pi_norm (z - z') (x,j)
      _ = _ := by simp
  have h := hc e g σ hσ hg a b
  change ‖(spinChartReadAmbient e g σ z x : Amb n) -
      spinChartReadAmbient e g σ z' x‖ ≤ _
  exact h.trans (mul_le_mul_of_nonneg_left H (mul_nonneg hC (abs_nonneg _))) |>.trans_eq (by
    change C * |g| * ((Fintype.card (Fin n) : ℝ) * ‖z - z'‖) =
      C * |g| * (Fintype.card (Fin n) : ℝ) * ‖z - z'‖
    ring)

/-- The hypotheses on the source in the affine tilted derivative formula are automatic. -/
theorem chart_source_bounded {X E : Type} [Fintype X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (e : Sph n)
    {g σ : ℝ} (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) ≤ 1 / 2)
    (f : (X → Amb n) → E) (hf : ContDiff ℝ 1 f) :
    let F := fun z : X × Fin n → ℝ => f (ambientConfig (spinChartReadAmbient e g σ z))
    ContDiff ℝ 1 F ∧ ∃ B : ℝ, ∀ z, ‖F z‖ + ‖fderiv ℝ F z‖ ≤ B := by
  intro F
  let q := fun z : X × Fin n → ℝ => ambientConfig (spinChartReadAmbient e g σ z)
  have hq : ContDiff ℝ 1 q := by
    have he : q = fun z => ambientChartReadout g σ ((e : Amb n), z) :=
      funext fun z => (ambientChartReadout_agrees e hσ (hg.trans_lt (by norm_num)) z).symm
    rw [he]
    exact (ambientChartReadout_smooth hσ (hg.trans_lt (by norm_num))).comp
      (contDiff_const.prodMk contDiff_id)
  obtain ⟨C, hC⟩ := chart_field_lipschitz (X := X) e hσ hg
  have hK := isCompact_closedBall (0 : X → Amb n) 1
  obtain ⟨A, hA⟩ := hK.bddAbove_image
    (hf.continuous.norm.add (hf.continuous_fderiv (by simp)).norm).continuousOn
  have hmem (z : X × Fin n → ℝ) : q z ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => by simp [q, ambientConfig]
  refine ⟨hf.comp hq, max A 0 * (1 + C), fun z => ?_⟩
  have h₀ := (hA ⟨q z, hmem z, rfl⟩).trans (le_max_left A 0)
  change ‖f (q z)‖ + ‖fderiv ℝ f (q z)‖ ≤ max A 0 at h₀
  change ‖f (q z)‖ + ‖fderiv ℝ (f ∘ q) z‖ ≤ _
  rw [fderiv_comp z (hf.differentiable (by simp) _) (hq.differentiable (by simp) _)]
  have hq' := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hC
  have hcomp : ‖(fderiv ℝ f (q z)).comp (fderiv ℝ q z)‖ ≤
      ‖fderiv ℝ f (q z)‖ * C :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hq' (norm_nonneg _))
  refine (add_le_add le_rfl hcomp).trans ?_
  rw [mul_add, mul_one]
  exact add_le_add (h₀.trans' (le_add_of_nonneg_right (norm_nonneg _)))
    (mul_le_mul_of_nonneg_right (h₀.trans' (le_add_of_nonneg_left (norm_nonneg _))) C.coe_nonneg)

end SigmaModel.SpinContraction
