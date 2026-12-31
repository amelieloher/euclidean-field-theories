module

public import SigmaModel.Statements.Prob.Sphere
public import SigmaModel.Proofs.Bg.Gauss.Sphere.SphereChart
public import SigmaModel.Proofs.Bg.Sphere.Calculus.SphereCalculus
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-! Graph coordinates and chord balls for P2:L3933–3937. -/

public section

open MeasureTheory Set Metric SigmaModel.Bg
open scoped ENNReal

namespace SigmaModel.BallPoincare

noncomputable section

variable {I : Type*}

/-- The ambient graph of the product of tangent planes. -/
@[expose] def graph (q : Config I 3) (z : ∀ i, SpinTangent (q i)) : I → Amb 3 :=
  fun i => spinGraphChart (q i) (z i)

theorem continuous_graph (q : Config I 3) : Continuous (graph q) :=
  continuous_pi fun i => (SphereGraphArea.continuous_spinGraphChart (q i)).comp
    (continuous_apply i)

private theorem tangent_inner (q : Sph 3) (z : SpinTangent q) :
    inner ℝ (q : Amb 3) (z : Amb 3) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property

private theorem graph_inner (q : Sph 3) (z : SpinTangent q) :
    inner ℝ (q : Amb 3) (spinGraphChart q z) = Real.sqrt (1 - ‖z‖ ^ 2) := by
  rw [spinGraphChart, inner_add_right, real_inner_smul_right, tangent_inner,
    real_inner_self_eq_norm_sq]
  simp

theorem graph_norm (q : Sph 3) (z : SpinTangent q) (hz : ‖z‖ ≤ 1) :
    ‖spinGraphChart q z‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, spinGraphChart, norm_add_sq_real]
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    real_inner_smul_left, tangent_inner]
  have h : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  change (Real.sqrt (1 - ‖z‖ ^ 2) * ‖(q : Amb 3)‖) ^ 2 +
    2 * (Real.sqrt (1 - ‖z‖ ^ 2) * 0) + ‖z‖ ^ 2 = 1 ^ 2
  have hh := Real.sq_sqrt h
  have hq : ‖(q : Amb 3)‖ = 1 := by simp
  rw [hq, mul_one, hh]
  ring

private theorem graph_chord_sq (q : Sph 3) (z : SpinTangent q) (hz : ‖z‖ ≤ 1) :
    ‖spinGraphChart q z - (q : Amb 3)‖ ^ 2 =
      2 - 2 * Real.sqrt (1 - ‖z‖ ^ 2) := by
  rw [norm_sub_sq_real, graph_norm q z hz, real_inner_comm, graph_inner]
  simp
  ring

/-- Orthogonal projection onto the pole's tangent plane is a contraction. -/
theorem graph_chord_lower (q : Sph 3) (z : SpinTangent q) :
    ‖z‖ ≤ ‖spinGraphChart q z - (q : Amb 3)‖ := by
  have he : spinGraphChart q z - (q : Amb 3) =
      (Real.sqrt (1 - ‖z‖ ^ 2) - 1) • (q : Amb 3) + (z : Amb 3) := by
    rw [spinGraphChart, sub_smul, one_smul]
    abel
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [he, norm_add_sq_real, real_inner_smul_left, tangent_inner]
  simp only [mul_zero, add_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- On the unit tangent ball the chord lies between the tangent length and twice it. -/
theorem graph_chord_bounds (q : Sph 3) (z : SpinTangent q) (hz : ‖z‖ ≤ 1) :
    ‖z‖ ≤ ‖spinGraphChart q z - (q : Amb 3)‖ ∧
      ‖spinGraphChart q z - (q : Amb 3)‖ ≤ 2 * ‖z‖ := by
  have hs : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hh := Real.sq_sqrt hs
  have hp := Real.sqrt_nonneg (1 - ‖z‖ ^ 2)
  have ht : Real.sqrt (1 - ‖z‖ ^ 2) ≤ 1 := by nlinarith
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [graph_chord_sq q z hz]
    nlinarith [sq_nonneg (1 - Real.sqrt (1 - ‖z‖ ^ 2))]
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [graph_chord_sq q z hz]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr ht)]

/-- Graph coordinates of length at most one give a spin configuration. -/
@[expose] def graphSpin (q : Config I 3) (z : ∀ i, SpinTangent (q i))
    (hz : ∀ i, ‖z i‖ ≤ 1) : Config I 3 :=
  fun i => ⟨graph q z i, mem_sphere_zero_iff_norm.mpr (graph_norm _ _ (hz i))⟩

theorem ambient_graphSpin (q : Config I 3) (z : ∀ i, SpinTangent (q i))
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    ambientConfig (graphSpin q z hz) = graph q z := by
  unfold ambientConfig graphSpin
  rfl

/-- The product of closed chord balls is compact. -/
theorem isCompact_chord (q : Config I 3) (r : ℝ) :
    IsCompact {v : Config I 3 | ∀ i, dist (v i) (q i) ≤ r} := by
  apply IsClosed.isCompact
  rw [show {v : Config I 3 | ∀ i, dist (v i) (q i) ≤ r} =
    ⋂ i, {v : Config I 3 | dist (v i) (q i) ≤ r} by ext v; simp]
  refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
  fun_prop

variable [Fintype I]

/-- The open chord balls have positive product probability. -/
theorem productBall_probability (q : Config I 3) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (probProductBall q r) := by
  let := isProbabilityMeasure_sphUnif (n := 3) (by decide)
  let : IsProbabilityMeasure (productUnif I 3) := by unfold productUnif; infer_instance
  apply isProbabilityMeasure_normalize
  · rw [Measure.restrict_apply_univ, productUnif]
    have he : {v : Config I 3 | ∀ i, dist (v i) (q i) < r} =
        univ.pi (fun i => ball (q i) r) := by ext v; simp [mem_ball]
    rw [he, Measure.pi_pi]
    have : (sphUnif 3).IsOpenPosMeasure := by
      unfold sphUnif normalize
      exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
      (isOpen_ball.measure_pos _ ⟨q i, mem_ball_self hr⟩).ne')
  · exact measure_ne_top _ _

end

end SigmaModel.BallPoincare
