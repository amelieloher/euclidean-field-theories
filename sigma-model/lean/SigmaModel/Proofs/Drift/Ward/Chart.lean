module

public import SigmaModel.Statements.Drift.Ward
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Infinitesimal rotation in the graph chart

For `DriftWardIdentity`, L2181–2193 and L2350–2356.
-/

@[expose] public section

namespace SigmaModel.DriftWard

noncomputable section

open Filter
open scoped Topology

def chartHeight {d : ℕ} (u : Amb d) : ℝ := Real.sqrt (1 - ‖u‖ ^ 2)

def chartGram {d : ℕ} {X : Type} (v : X → Amb d) (x y : X) : ℝ :=
  chartHeight (v x) * chartHeight (v y) + inner ℝ (v x) (v y)

def rotationVelocity {d : ℕ} {X : Type} (v : X → Amb d) (w : Amb d) : X → Amb d :=
  fun x => chartHeight (v x) • w

theorem chartHeight_smooth {d : ℕ} {n : WithTop ℕ∞} {u : Amb d} (hu : ‖u‖ < 1) :
    ContDiffAt ℝ n chartHeight u := by
  have hpos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  exact (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hpos.ne'

theorem chartGram_smooth {d : ℕ} {X : Type} [Fintype X] {n : WithTop ℕ∞}
    {v : X → Amb d} (hv : ∀ x, ‖v x‖ < 1) : ContDiffAt ℝ n chartGram v := by
  apply contDiffAt_pi.2
  intro x
  apply contDiffAt_pi.2
  intro y
  have hp (z : X) : ContDiffAt ℝ n (fun v : X → Amb d => v z) v :=
    (ContinuousLinearMap.proj z : (X → Amb d) →L[ℝ] Amb d).contDiff.contDiffAt
  exact (((chartHeight_smooth (hv x)).comp v (hp x)).mul
    ((chartHeight_smooth (hv y)).comp v (hp y))).add ((hp x).inner ℝ (hp y))

private theorem height_along_rotation {d : ℕ} (u w : Amb d) (hu : ‖u‖ < 1) :
    HasDerivAt (fun t : ℝ => chartHeight (u + t • (chartHeight u • w)))
      (-inner ℝ u w) 0 := by
  let b := chartHeight u • w
  have hb : HasDerivAt (fun t : ℝ => u + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add u
  have hp : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h := ((hb.inner ℝ hb).const_sub 1).sqrt
    (by simpa [real_inner_self_eq_norm_sq] using hp.ne')
  have he : (-(inner ℝ (u + (0 : ℝ) • b) b + inner ℝ b (u + (0 : ℝ) • b))) /
      (2 * √(1 - inner ℝ (u + (0 : ℝ) • b) (u + (0 : ℝ) • b))) = -inner ℝ u w := by
    rw [zero_smul, add_zero, real_inner_comm b u, real_inner_self_eq_norm_sq]
    simp only [b, real_inner_smul_left, chartHeight, real_inner_comm w u]
    field_simp [Real.sqrt_ne_zero'.mpr hp]
    ring
  simp only [real_inner_self_eq_norm_sq] at he h
  rw [he] at h
  simpa only [chartHeight, b] using h

theorem gram_along_rotation {d : ℕ} {X : Type} [Fintype X]
    (v : X → Amb d) (w : Amb d) (hv : ∀ x, ‖v x‖ < 1) :
    HasDerivAt (fun t : ℝ => chartGram (v + t • rotationVelocity v w)) 0 0 := by
  apply hasDerivAt_pi.2
  intro x
  apply hasDerivAt_pi.2
  intro y
  have hd (x : X) : HasDerivAt (fun t : ℝ => v x + t • (chartHeight (v x) • w))
      (chartHeight (v x) • w) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (chartHeight (v x) • w)).const_add (v x)
  have h := ((height_along_rotation (v x) w (hv x)).mul
    (height_along_rotation (v y) w (hv y))).add ((hd x).inner ℝ (hd y))
  have hz : (-inner ℝ (v x) w) * chartHeight (v y + (0 : ℝ) • (chartHeight (v y) • w)) +
        chartHeight (v x + 0 • (chartHeight (v x) • w)) * (-inner ℝ (v y) w) +
        (inner ℝ (v x + 0 • (chartHeight (v x) • w)) (chartHeight (v y) • w) +
        inner ℝ (chartHeight (v x) • w) (v y + 0 • (chartHeight (v y) • w))) = 0 := by
    simp only [zero_smul, add_zero, real_inner_smul_right, real_inner_smul_left,
      real_inner_comm w (v y)]
    ring
  convert h using 1
  all_goals first | rfl | simpa only [zero_smul, add_zero, Pi.zero_apply] using hz.symm

theorem ambient_inner_chart {d : ℕ} (u v : Amb d) :
    inner ℝ (driftChart u) (driftChart v) =
      chartHeight u * chartHeight v + inner ℝ u v := by
  simp only [driftChart, chartHeight, PiLp.inner_apply, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  congr 1
  exact mul_comm (Real.sqrt (1 - ‖v‖ ^ 2)) (Real.sqrt (1 - ‖u‖ ^ 2))

theorem chartSpin_val {d : ℕ} {u : Amb d} (hu : ‖u‖ < 1) :
    (driftChartSpin u : Amb (d + 1)) = driftChart u := by
  have hpos : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hnorm : ‖driftChart u‖ = 1 := by
    have h := ambient_inner_chart u u
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← pow_two, chartHeight,
      Real.sq_sqrt hpos] at h
    nlinarith [norm_nonneg (driftChart u)]
  simp [driftChartSpin, hnorm]

theorem chartGram_eventually_neg {d : ℕ} {X : Type} (v : X → Amb d) :
    chartGram (-v) = chartGram v := by
  funext x y
  simp [chartGram, chartHeight, norm_neg]

theorem eventually_small_field {d : ℕ} {X : Type} [Fintype X] :
    ∀ᶠ (v : X → Amb d) in 𝓝 0, ∀ x, ‖v x‖ < 1 := by
  rw [Filter.eventually_all]
  intro x
  have h : Continuous (fun v : X → Amb d => ‖v x‖) :=
    (continuous_apply x).norm
  exact h.continuousAt.eventually_lt continuousAt_const (by simp)

end

end SigmaModel.DriftWard
