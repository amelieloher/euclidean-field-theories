module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Differentiating the radial average

The derivative of the radial inverse involves an average along the segment from
the center to the current point. Integration preserves the smoothness of the
integrand in the point, including at the center.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace KPZ.DiskProblem

public noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem continuous_integral_segment {f : E → ℝ → F} (hf : Continuous f.uncurry) :
    Continuous (fun x => ∫ t in (0 : ℝ)..1, f x t) := by
  convert continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ)) hf
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) using 1
  funext x
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (integral_Icc_eq_integral_Ioc (μ := (volume : Measure ℝ))).symm

private theorem hasFDerivAt_integral_segment {f : E → ℝ → F} {f' : E → ℝ → E →L[ℝ] F}
    (hf : Continuous f.uncurry) (hf' : Continuous f'.uncurry)
    (hd : ∀ x t, HasFDerivAt (fun y => f y t) (f' x t) x) (x : E) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, f y t)
      (∫ t in (0 : ℝ)..1, f' x t) x := by
  have hc : IsCompact (closedBall x 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hc.image hf'.norm).bddAbove
  have hct (y : E) : Continuous (f y) := hf.comp (continuous_const.prodMk continuous_id)
  have hc' : Continuous (f' x) := hf'.comp (continuous_const.prodMk continuous_id)
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (s := ball x 1) (bound := fun _ => M) (ball_mem_nhds _ zero_lt_one)
  · exact Eventually.of_forall fun y => (hct y).aestronglyMeasurable
  · exact (hct x).intervalIntegrable _ _
  · exact hc'.aestronglyMeasurable
  · filter_upwards with t ht y hy
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hM ⟨(y, t), ⟨ball_subset_closedBall hy, ht.1.le, ht.2⟩, rfl⟩
  · exact continuous_const.intervalIntegrable _ _
  · exact Eventually.of_forall fun t _ y _ => hd y t

private theorem contDiff_integral_segment {n : ℕ} {f : E → ℝ → F}
    (hf : ContDiff ℝ n f.uncurry) :
    ContDiff ℝ n (fun x => ∫ t in (0 : ℝ)..1, f x t) := by
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.2 (continuous_integral_segment hf.continuous)
  | succ n ih =>
    simp only [Nat.cast_succ] at hf ⊢
    let f' (x : E) (t : ℝ) : E →L[ℝ] F :=
      (fderiv ℝ f.uncurry (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hdf : ContDiff ℝ n (fderiv ℝ f.uncurry) :=
      (contDiff_succ_iff_fderiv.mp hf).2.2
    have hc' : ContDiff ℝ n f'.uncurry := by
      change ContDiff ℝ n (fun p : E × ℝ =>
        (fderiv ℝ f.uncurry p).comp (ContinuousLinearMap.inl ℝ E ℝ))
      exact (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip
        (ContinuousLinearMap.inl ℝ E ℝ) |>.contDiff.comp hdf
    refine contDiff_succ_iff_hasFDerivAt.mpr ⟨_, ih hc', ?_⟩
    intro x
    apply hasFDerivAt_integral_segment hf.continuous hc'.continuous
    intro y t
    have hyt : HasFDerivAt (fun z : E => (z, t)) (ContinuousLinearMap.inl ℝ E ℝ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    exact ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y hyt

/-- The factor left after dividing the radial gradient by the position vector. -/
def segmentAverage (g : E → F) (x : E) : F :=
  ∫ t in (0 : ℝ)..1, t • g (t • x)

omit [FiniteDimensional ℝ E] in
theorem segmentAverage_apply (g : E → F) (x : E) :
    segmentAverage g x = ∫ t in (0 : ℝ)..1, t • g (t • x) := by rfl

theorem contDiff_segmentAverage {n : ℕ} {g : E → F} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (segmentAverage g) := by
  unfold segmentAverage
  apply contDiff_integral_segment
  change ContDiff ℝ n (fun p : E × ℝ => p.2 • g (p.2 • p.1))
  exact contDiff_snd.smul (hg.comp (contDiff_snd.smul contDiff_fst))

end

end KPZ.DiskProblem
