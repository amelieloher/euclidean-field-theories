module

public import SigmaModel.Defs.Spin.Chart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The graph chart for SpinActionExpansion

L3293–L3300 and L3472–L3477. On the region where the cutoff is one, the chart
height and the tangent coordinates give the spin and its scalar products.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

/-- The scalar graph height, expressed on ambient tangent coordinates. -/
@[expose] def chartHeight {n : ℕ} (v : Amb n) : ℝ :=
  Real.sqrt (1 - ‖v‖ ^ 2)

/-- Scalar products of two spins written in the same graph chart. -/
@[expose] def graphInner {n : ℕ} (u v : Amb n) : ℝ :=
  chartHeight u * chartHeight v + inner ℝ u v

private theorem tangent_inner_zero {n : ℕ} {e : Sph n} (v : Bg.SpinTangent e) :
    inner ℝ (e : Amb n) (v : Amb n) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property

theorem graphChart_inner {n : ℕ} {e : Sph n} (u v : Bg.SpinTangent e) :
    inner ℝ (Bg.spinGraphChart e u) (Bg.spinGraphChart e v) =
      graphInner (u : Amb n) (v : Amb n) := by
  have hu : inner ℝ (u : Amb n) (e : Amb n) = 0 :=
    (real_inner_comm _ _).trans (tangent_inner_zero u)
  simp [Bg.spinGraphChart, graphInner, chartHeight, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hu, tangent_inner_zero v, mul_comm]

theorem graphChart_mem_sphere {n : ℕ} (e : Sph n) (v : Bg.SpinTangent e)
    (hv : ‖v‖ ≤ 1) : Bg.spinGraphChart e v ∈ Metric.sphere (0 : Amb n) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖Bg.spinGraphChart e v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, graphChart_inner, graphInner, ← pow_two, chartHeight]
    change (√(1 - ‖v‖ ^ 2)) ^ 2 + inner ℝ (v : Amb n) (v : Amb n) = 1
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg v]), real_inner_self_eq_norm_sq]
    change 1 - ‖v‖ ^ 2 + ‖v‖ ^ 2 = 1
    ring
  nlinarith [norm_nonneg (Bg.spinGraphChart e v)]

theorem clip_eq_self {n : ℕ} {e : Sph n} {σ : ℝ} (hσ : 0 < σ)
    (v : Bg.SpinTangent e) (hv : ‖v‖ ≤ σ ^ 20) :
    spinChartClip σ v = v := by
  unfold spinChartClip Bg.descendingCutoff
  have hr := (div_le_one (pow_pos hσ 20)).mpr hv
  have ha : (‖v‖ / σ ^ 20 - 1) / (2 - 1) ≤ 0 := by linarith
  rw [Real.smoothTransition.zero_of_nonpos ha, sub_zero, one_smul]

theorem chartPoint_eq_graph {n : ℕ} (e : Sph n) {g σ : ℝ} (hσ : 0 < σ)
    (v : Bg.SpinTangent e) (hv : ‖v‖ ≤ σ ^ 20) (hg : ‖g • v‖ ≤ 1) :
    (spinChartPoint e g σ v : Amb n) = Bg.spinGraphChart e (g • v) := by
  unfold spinChartPoint
  dsimp only
  rw [clip_eq_self hσ v hv, dite_eq_left (graphChart_mem_sphere e _ hg)]

theorem spinProj_norm_le {n : ℕ} (e : Sph n) (v : Amb n) :
    ‖Bg.spinProj e v‖ ≤ ‖v‖ := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have h : ‖Bg.spinProj e v‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ (e : Amb n) v ^ 2 := by
    rw [Bg.spinProj, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm v (e : Amb n), he]
    ring
  nlinarith [sq_nonneg (inner ℝ (e : Amb n) v), norm_nonneg (Bg.spinProj e v), norm_nonneg v]

theorem norm_projectCoordinates_le {X : Type} [Fintype X] {n : ℕ} (e : Sph n)
    (z : X × Fin n → ℝ) (x : X) :
    ‖spinChartProject e z x‖ ≤ Real.sqrt n * ‖z‖ := by
  refine (spinProj_norm_le e _).trans ?_
  let v : Amb n := WithLp.toLp 2 fun j : Fin n => z (x, j)
  have hv : ‖v‖ ^ 2 = ∑ j : Fin n, ‖z (x, j)‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  have hsum : (∑ j : Fin n, ‖z (x, j)‖ ^ 2) ≤ (n : ℝ) * ‖z‖ ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin n, ‖z‖ ^ 2 :=
        Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z (x, j)) _
      _ = _ := by simp
  have hsq : (Real.sqrt n * ‖z‖) ^ 2 = (n : ℝ) * ‖z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  change ‖v‖ ≤ _
  nlinarith [norm_nonneg v, mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (norm_nonneg z)]

theorem graphChart_project {n : ℕ} (e : Sph n) (v : Bg.SpinTangent e) :
    Bg.spinProj e (Bg.spinGraphChart e v) = (v : Amb n) := by
  rw [Bg.spinProj, Bg.spinGraphChart, inner_add_right, real_inner_smul_right,
    tangent_inner_zero v, real_inner_self_eq_norm_sq]
  have he : ‖(e : Amb n)‖ = 1 := by simp
  rw [he, one_pow, mul_one, add_zero, add_sub_cancel_left]

/-- The ambient projection for the common chart. -/
def chartTangentCLM {n : ℕ} (e : Sph n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ (Amb n) - (innerSL ℝ (e : Amb n)).smulRight (e : Amb n)

theorem chartTangentCLM_apply {n : ℕ} (e : Sph n) (v : Amb n) :
    chartTangentCLM e v = Bg.spinProj e v := by
  simp [chartTangentCLM, Bg.spinProj]

/-- The graph formula as an ambient function of the tangent vector. -/
@[expose] def ambientGraph {n : ℕ} (e : Sph n) (v : Amb n) : Amb n :=
  chartHeight v • (e : Amb n) + v

end

end SigmaModel.SpinActionExpansion
