module

public import KPZ.Statements.Foundations.Bridge
import KPZ.Proofs.Foundations.Bridge.Law
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Uniqueness of the standard bridge

The finite-dimensional marginals are determined by their Gaussian means and covariances.
Projective uniqueness and the evaluation characterization of the path Borel space give uniqueness
on continuous paths.
-/

namespace KPZ.Foundations

open MeasureTheory ProbabilityTheory
open scoped unitInterval ProbabilityTheory

noncomputable section

private abbrev BridgePath := C(unitInterval, Plane)

private def evalAll (b : BridgePath) (t : unitInterval) : Plane := b t

private theorem measurable_evalAll : Measurable evalAll :=
  measurable_pi_iff.2 ContinuousMap.measurable_eval

private theorem evalAll_comap : MeasurableSpace.comap evalAll MeasurableSpace.pi =
    (inferInstance : MeasurableSpace BridgePath) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  unfold MeasurableSpace.pi
  rw [MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, Function.comp_def, evalAll]

private def finiteEval (J : Finset unitInterval) (b : BridgePath) (t : J) : Plane :=
  b t.val

private theorem measurable_finiteEval (J : Finset unitInterval) : Measurable (finiteEval J) :=
  measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t.val

private theorem finiteEval_mean {μ : Measure BridgePath} (h : IsStdBridge μ)
    (J : Finset unitInterval) : ∫ x, x ∂(μ.map (finiteEval J)) = 0 := by
  have hG := h.isGaussianProcess.hasGaussianLaw J
  have hi : Integrable (finiteEval J) μ := hG.integrable
  rw [integral_map (measurable_finiteEval J).aemeasurable (by fun_prop)]
  funext t
  change (∫ b, finiteEval J b ∂μ) t = 0
  have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => Plane) t).integral_comp_comm hi
  change (∫ b : BridgePath, b t.val ∂μ) = (∫ b, finiteEval J b ∂μ) t at hc
  rw [← hc]
  exact h.integral_eval t.val

private theorem finiteEval_cov {μ : Measure BridgePath} (h : IsStdBridge μ)
    (J : Finset unitInterval) (L M : (J → Plane) →L[ℝ] ℝ)
    (w z : J × Fin 2 → ℝ)
    (hw : ∀ b : J → Plane, L b = ∑ a, w a * b a.1 a.2)
    (hz : ∀ b : J → Plane, M b = ∑ a, z a * b a.1 a.2) :
    covarianceBilinDual (μ.map (finiteEval J)) L M =
      ∑ a, ∑ b, w a * (z b *
        if a.2 = b.2 then min (a.1.val : ℝ) b.1.val - a.1.val * b.1.val else 0) := by
  classical
  have hp := h.isProbabilityMeasure
  have hG : IsGaussian (μ.map (finiteEval J)) :=
    (h.isGaussianProcess.hasGaussianLaw J).isGaussian_map
  rw [covarianceBilinDual_eq_covariance (IsGaussian.hasGaussianLaw_id.memLp_two),
    covariance_map_fun L.continuous.aestronglyMeasurable M.continuous.aestronglyMeasurable
      (measurable_finiteEval J).aemeasurable]
  simp only [hw, hz, finiteEval]
  have hLp (a : J × Fin 2) : MemLp (fun b : BridgePath => b a.1.val a.2) 2 μ :=
    (((h.isGaussianProcess.hasGaussianLaw_eval a.1.val).map
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) a.2 (𝕜 := ℝ)))).memLp_two
  rw [covariance_fun_sum_fun_sum (fun a => (hLp a).const_mul (w a))
    (fun a => (hLp a).const_mul (z a))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_eq_sub (hLp a) (hLp b)]
  have he (c : J × Fin 2) : (∫ b : BridgePath, b c.1.val c.2 ∂μ) = 0 := by
    have hc := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) c.2 (𝕜 := ℝ)).integral_comp_comm
      (h.isGaussianProcess.hasGaussianLaw_eval c.1.val).integrable
    change (∫ b : BridgePath, b c.1.val c.2 ∂μ) =
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) c.2 (𝕜 := ℝ)) (∫ b : BridgePath, b c.1.val ∂μ) at hc
    rw [h.integral_eval, map_zero] at hc
    exact hc
  simp only [he, mul_zero, sub_zero, Pi.mul_apply, h.integral_coord_mul]

private theorem finiteEval_law_eq {μ ν : Measure BridgePath} (hμ : IsStdBridge μ)
    (hν : IsStdBridge ν) (J : Finset unitInterval) :
    μ.map (finiteEval J) = ν.map (finiteEval J) := by
  have hGμ : IsGaussian (μ.map (finiteEval J)) :=
    (hμ.isGaussianProcess.hasGaussianLaw J).isGaussian_map
  have hGν : IsGaussian (ν.map (finiteEval J)) :=
    (hν.isGaussianProcess.hasGaussianLaw J).isGaussian_map
  refine IsGaussian.ext_covarianceBilinDual
    ((finiteEval_mean hμ J).trans (finiteEval_mean hν J).symm) ?_
  ext L M
  obtain ⟨w, hw⟩ := bridge_finset_linearForm L
  obtain ⟨z, hz⟩ := bridge_finset_linearForm M
  exact (finiteEval_cov hμ J L M w z hw hz).trans (finiteEval_cov hν J L M w z hw hz).symm

public theorem stdBridgeUnique : StdBridgeUnique.Stmt := by
  intro μ hμ
  have hν : IsStdBridge KPZ.stdBridge := stdBridge
  have hp := hν.isProbabilityMeasure
  let laws (J : Finset unitInterval) := KPZ.stdBridge.map (finiteEval J)
  have hl (J : Finset unitInterval) : IsFiniteMeasure (laws J) := by
    dsimp [laws]
    infer_instance
  have hproj (ν : Measure BridgePath) (h : IsStdBridge ν) :
      IsProjectiveLimit (ν.map evalAll) laws := by
    intro J
    rw [Measure.map_map J.measurable_restrict measurable_evalAll]
    exact finiteEval_law_eq h hν J
  have he := (hproj μ hμ).unique (hproj KPZ.stdBridge hν)
  ext s hs
  have hm : @MeasurableSet BridgePath (MeasurableSpace.comap evalAll MeasurableSpace.pi) s := by
    rw [evalAll_comap]
    exact hs
  obtain ⟨u, hu, rfl⟩ := hm
  rw [← Measure.map_apply measurable_evalAll hu, he, Measure.map_apply measurable_evalAll hu]

end

end KPZ.Foundations
