module

import KPZ.Proofs.Common.HeatAverages
public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Spatial
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Continuity of heat averaging at zero duration

With a fixed heat density at unit time, the observation point is
`x + √τ z`. Boundedness permits the limit through the integral.
Periodicity upgrades compact-open convergence to uniform convergence.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations.FlowExistence

open HeightHeat

/-- Heat averaging extends continuously to time zero as a map into continuous heights. -/
public theorem exists_heat_extension {f : Plane → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
    ∃ V : ℝ → Height, Continuous V ∧ (⇑(V 0) = f) ∧
      ∀ t, 0 < t → ⇑(V t) = heatAverage t f := by
  let F (p : ℝ × Plane) (y : Plane) := heatKernel 1 y * f (p.2 + Real.sqrt p.1 • y)
  have hc : Continuous (fun p : ℝ × Plane => ∫ y, F p y) := by
    apply continuous_iff_continuousAt.2
    intro p
    have hK : Integrable (fun y => heatKernel 1 y * B) := by
      have h := (kernel_integrable (show (0 : ℝ) < 1 by norm_num) (0 : Plane)).mul_const B
      simpa only [zero_sub, heatKernel, norm_neg] using h
    apply tendsto_integral_filter_of_dominated_convergence (fun y => heatKernel 1 y * B)
    · exact Eventually.of_forall fun z => (show Continuous (F z) from by
          unfold F heatKernel
          fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun z => Eventually.of_forall fun y => by
        dsimp only [F]
        rw [norm_mul, Real.norm_of_nonneg (kernel_pos (by norm_num : (0 : ℝ) < 1) _).le, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB _) (kernel_pos (by norm_num : (0 : ℝ) < 1) _).le
    · exact hK
    · exact Eventually.of_forall fun y => (show Continuous (fun p => F p y) from by
          unfold F
          fun_prop).continuousAt.tendsto
  let V (t : ℝ) : Height :=
    ⟨fun x => ∫ y, F (t, x) y, hc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨V, ContinuousMap.continuous_of_continuous_uncurry V hc, funext fun x => ?_,
    fun t ht => funext fun x => (KPZ.heatAverage_scaled ht f x).symm⟩
  change (∫ y, F (0, x) y) = f x
  simp only [F, Real.sqrt_zero, zero_smul, add_zero, integral_mul_const]
  have h := kernel_mass (s := 1) (by norm_num) (0 : Plane)
  simp only [zero_sub, heatKernel, norm_neg] at h
  change (∫ y : Plane, heatKernel 1 y) * f x = f x
  unfold heatKernel
  rw [h, one_mul]

/-- Every periodic continuous height is a uniform limit of smooth periodic heights. -/
public theorem exists_smooth_periodic_approx {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (h : Height) (hh : IsPeriodic l h) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Height, IsPeriodic l g ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x, ‖g x - h x‖ < ε := by
  obtain ⟨B, hB⟩ := Tools.bounded_of_periodic hl hlt hh
  obtain ⟨V, hVc, hV0, hV⟩ := exists_heat_extension h.continuous hB
  have hV0' : V 0 = h := ContinuousMap.ext fun x => congrFun hV0 x
  let K := Metric.closedBall (0 : Plane) l.toReal
  have hVt : Tendsto V (𝓝 0) (𝓝 (V 0)) := hVc.continuousAt
  have ht := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hVt) K
    (isCompact_closedBall _ _)
  have hεt := (Metric.tendstoUniformlyOn_iff.mp ht) ε hε
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, hclose, ht⟩ := ((hεt.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and hp).exists
  have hper : IsPeriodic l (V t) := (hV t ht).symm ▸ heatAverage_periodic t hh
  refine ⟨V t, hper, (hV t ht).symm ▸ heatAverage_contDiff ht h.continuous.measurable hB, fun x => ?_⟩
  rw [← Tools.apply_torusRep hper x, ← Tools.apply_torusRep hh x]
  have hx : torusRep l x ∈ K := by
    change dist (torusRep l x) 0 ≤ l.toReal
    rw [dist_zero_right]
    exact Tools.norm_torusRep_le hl hlt x
  have hc := hclose _ hx
  rwa [hV0', dist_comm, dist_eq_norm] at hc

end KPZ.Foundations.FlowExistence
