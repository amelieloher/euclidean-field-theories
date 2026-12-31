module

public import SigmaModel.Statements.JoinCont.Isolation
public import SigmaModel.Proofs.JoinCont.InverseBounds.General
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # `JoinContInverseBounds` (P2:L4129–4152, L4509–4514)

Uniform inverse bounds for the stereographic chart `joinStereo ∘ v` over a compact set `K` of
regular values. The chart domain is open and the chart is `C²` there. Since `v` is north near
the circle of radius `r`, and `‖joinStereo w‖` is bounded only away from north, all points with
chart value within `1` of `K` lie in one compact subset of the chart domain. The rest is
`exists_uniform_inverse_bounds`.
-/

public section

namespace SigmaModel.JoinContInverseBounds

/-- A unit vector with third coordinate one is the north pole. -/
theorem eq_joinNorth_of_apply_two {w : Amb 3} (hw : ‖w‖ = 1) (h2 : w 2 = 1) :
    w = joinNorth := by
  have h := EuclideanSpace.real_norm_sq_eq w
  rw [hw, Fin.sum_univ_three, h2] at h
  have h0 : w 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (by linarith [sq_nonneg (w 0), sq_nonneg (w 1)])
  have h1 : w 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (by linarith [sq_nonneg (w 0), sq_nonneg (w 1)])
  ext i
  fin_cases i <;> simp [joinNorth, h0, h1, h2]

/-- A bound for the stereographic coordinate keeps a unit vector away from north. -/
theorem apply_two_le_of_norm_joinStereo_le {w : Amb 3} (hw : ‖w‖ = 1) (hne : w ≠ joinNorth)
    {B : ℝ} (hB : ‖joinStereo w‖ ≤ B) : w 2 ≤ 1 - 2 / (B ^ 2 + 1) := by
  have h := EuclideanSpace.real_norm_sq_eq w
  rw [hw, Fin.sum_univ_three] at h
  have h2 : w 2 ≠ 1 := fun h2 => hne (eq_joinNorth_of_apply_two hw h2)
  have hle : w 2 ≤ 1 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hpos : 0 < 1 - w 2 := sub_pos.mpr (lt_of_le_of_ne hle h2)
  have hsq : ‖joinStereo w‖ ^ 2 * (1 - w 2) = 1 + w 2 := by
    have h3 : ‖(WithLp.toLp 2 ![w 0, w 1] : E2)‖ ^ 2 = (1 - w 2) * (1 + w 2) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination -h
    rw [joinStereo, norm_smul, mul_pow, h3, norm_inv, Real.norm_of_nonneg hpos.le]
    field_simp
  have hB2 : ‖joinStereo w‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have hmul := mul_le_mul_of_nonneg_right hB2 hpos.le
  have h4 : 2 / (B ^ 2 + 1) ≤ 1 - w 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The stereographic chart is smooth where the third coordinate is not one. -/
theorem contDiffAt_joinStereo {w : Amb 3} (h2 : w 2 ≠ 1) : ContDiffAt ℝ 2 joinStereo w := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun w : Amb 3 => w i) w := fun _ =>
    contDiffAt_piLp_apply 2
  refine ContDiffAt.smul ((contDiffAt_const.sub (hc 2)).inv (sub_ne_zero.mpr (Ne.symm h2))) ?_
  refine (contDiffAt_piLp 2).mpr fun i => ?_
  fin_cases i
  · exact hc 0
  · exact hc 1

/-- C4 quantitative inverse bounds over a compact regular-value set. -/
theorem proof : JoinContInverseBounds.Stmt := by
  intro R r _ hrR v hv hcollar K hK hregK
  obtain ⟨d₀, hd₀, hnorth⟩ := hcollar
  have hball : Metric.closedBall (0 : E2) r ⊆ joinContRegion R :=
    Metric.closedBall_subset_ball (by linarith)
  have hopen : IsOpen (joinContRegion R) := Metric.isOpen_ball
  have hreg : ∀ x ∈ joinChartDomain v r, x ∈ joinContRegion R :=
    fun x hx => hball (Metric.ball_subset_closedBall hx.1)
  have hU : IsOpen (joinChartDomain v r) := by
    have h := (hv.1.continuousOn.mono (Metric.ball_subset_closedBall.trans hball)
      ).isOpen_inter_preimage (Metric.isOpen_ball (x := (0 : E2)) (ε := r))
      (isOpen_compl_singleton (x := joinNorth))
    exact h
  have hF : ContDiffOn ℝ 2 (joinStereo ∘ v) (joinChartDomain v r) := by
    intro x hx
    have hxR := hreg x hx
    have h2 : (v x) 2 ≠ 1 := fun h => hx.2 (eq_joinNorth_of_apply_two (hv.2 x hxR) h)
    exact ((contDiffAt_joinStereo h2).comp x
      (hv.1.contDiffAt (hopen.mem_nhds hxR))).contDiffWithinAt
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  set δ : ℝ := 2 / ((B + 1) ^ 2 + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  set Q : Set E2 := Metric.closedBall 0 r ∩ (fun x => (v x) 2) ⁻¹' Set.Iic (1 - δ) with hQdef
  have hQ : IsCompact Q := by
    have hcont : ContinuousOn (fun x => (v x) 2) (Metric.closedBall 0 r) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
        (hv.1.continuousOn.mono hball)
    exact (isCompact_closedBall (0 : E2) r).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic)
      Set.inter_subset_left
  have hQU : Q ⊆ joinChartDomain v r := by
    intro x hx
    have hne : v x ≠ joinNorth := by
      intro h
      have h1 : (v x) 2 ≤ 1 - δ := hx.2
      have h2 : (joinNorth : Amb 3) 2 = 1 := by simp [joinNorth]
      rw [h, h2] at h1
      linarith
    have hxr : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx.1
    refine ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne hxr fun h => hne (hnorth x ?_)), hne⟩
    rwa [h, sub_self, abs_zero]
  refine exists_uniform_inverse_bounds hU hF hQ hQU hK one_pos ?_ ?_
  · intro x hx y hy hclose
    have hbound : ‖joinStereo (v x)‖ ≤ B + 1 := by
      have h := norm_le_norm_add_norm_sub' (joinStereo (v x)) y
      have h1 : ‖joinStereo (v x) - y‖ < 1 := hclose
      linarith [hB y hy]
    exact ⟨Metric.ball_subset_closedBall hx.1,
      apply_two_le_of_norm_joinStereo_le (hv.2 x (hreg x hx)) hx.2 hbound⟩
  · intro x hx hFx
    exact ⟨(fderiv ℝ (joinStereo ∘ v) x).toContinuousLinearEquivOfDetNeZero
      (hregK _ hFx x hx rfl),
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩

end SigmaModel.JoinContInverseBounds
