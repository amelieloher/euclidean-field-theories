module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! # Weak limits of unbounded continuous tests, P2:L5424

The clipping argument, from `abs_le_one_add_sq` to `tendsto_integral_of_uniform_sq`, is copied
with small changes from the formalization of the four-dimensional model, `archive/v1/Phi44/State/WeakMoments.lean`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.EntropyMoments

/-- A uniform integral bound for a nonnegative continuous function passes to a weak limit. -/
theorem integral_bound_of_weak {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto μ atTop (𝓝 ν)) {f : X → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {C : ℝ}
    (hb : ∀ j, Integrable f (μ j).toMeasure ∧ (∫ x, f x ∂(μ j).toMeasure) ≤ C) :
    Integrable f ν.toMeasure ∧ (∫ x, f x ∂ν.toMeasure) ≤ C := by
  have hC : 0 ≤ C := (integral_nonneg hn).trans (hb 0).2
  have hl := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := ν.toMeasure) (μs := fun j => (μ j).toMeasure) hf hn
    (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG)
  have hbound : (∫⁻ x, ENNReal.ofReal (f x) ∂ν.toMeasure) ≤ ENNReal.ofReal C := by
    refine hl.trans (liminf_le_of_frequently_le (Eventually.of_forall fun j => ?_).frequently)
    rw [← ofReal_integral_eq_lintegral_ofReal (hb j).1 (Eventually.of_forall hn)]
    exact ENNReal.ofReal_le_ofReal (hb j).2
  have hi := integrable_toReal_of_lintegral_ne_top hf.measurable.ennreal_ofReal.aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  have hint : Integrable f ν.toMeasure := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using hi
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hC)

private theorem abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private theorem clip_error (x : ℝ) {R : ℝ} (hR : 0 < R) :
    |x - max (-R) (min R x)| ≤ x ^ 2 / R := by
  rw [le_div_iff₀ hR]
  rcases le_or_gt x R with hx | hx
  · rw [min_eq_right hx]
    rcases le_or_gt (-R) x with hx' | hx'
    · simp [max_eq_right hx', sq_nonneg]
    · rw [max_eq_left hx'.le, abs_of_nonpos (by linarith : x - -R ≤ 0)]
      nlinarith [mul_nonneg (show 0 ≤ -x by linarith) (show 0 ≤ -R - x by linarith)]
  · rw [min_eq_left hx.le, max_eq_right (by linarith : -R ≤ R),
      abs_of_nonneg (by linarith : 0 ≤ x - R)]
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - R by linarith)]

private noncomputable def clipped {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 < R) : BoundedContinuousFunction X ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max (-R) (min R (f x)), continuous_const.max (continuous_const.min hf)⟩
    (2 * R) (by
      intro x y
      change dist (max (-R) (min R (f x))) (max (-R) (min R (f y))) ≤ _
      rw [Real.dist_eq, abs_le]
      have h (z : X) : max (-R) (min R (f z)) ∈ Set.Icc (-R) R :=
        ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      exact ⟨by linarith [(h x).1, (h y).2], by linarith [(h x).2, (h y).1]⟩)

private theorem abs_integral_sub_clipped {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) {f : X → ℝ} (hf : Continuous f)
    {R C : ℝ} (hR : 0 < R) (hi : Integrable (fun x => f x ^ 2) (μ : Measure X))
    (hC : (∫ x, f x ^ 2 ∂(μ : Measure X)) ≤ C) :
    |(∫ x, f x ∂(μ : Measure X)) - ∫ x, clipped hf hR x ∂(μ : Measure X)| ≤ C / R := by
  have hfi : Integrable f (μ : Measure X) :=
    ((integrable_const (1 : ℝ)).add hi).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, Pi.add_apply] using abs_le_one_add_sq (f x))
  have hclip := (clipped hf hR).integrable (μ := (μ : Measure X))
  rw [← integral_sub hfi hclip]
  calc
    _ ≤ ∫ x, |f x - clipped hf hR x| ∂(μ : Measure X) := abs_integral_le_integral_abs
    _ ≤ ∫ x, f x ^ 2 / R ∂(μ : Measure X) :=
      integral_mono ((hfi.sub hclip).abs) (hi.div_const R)
        (fun x => clip_error (f x) hR)
    _ ≤ C / R := by rw [integral_div]; gcongr

/-- Weak convergence against an unbounded continuous observable with uniformly bounded
second moments, including a finite second moment at the limiting law.
Adapted from the formalization of the four-dimensional model, archive/v1/Phi44/State/WeakMoments.lean.
-/
theorem tendsto_integral_of_uniform_sq {ι X : Type*} {l : Filter ι}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {f : X → ℝ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ i, Integrable (fun x => f x ^ 2) (μs i : Measure X) ∧
      (∫ x, f x ^ 2 ∂(μs i : Measure X)) ≤ C)
    (hlim : Integrable (fun x => f x ^ 2) (μ : Measure X) ∧
      (∫ x, f x ^ 2 ∂(μ : Measure X)) ≤ C) :
    Tendsto (fun i => ∫ x, f x ∂(μs i : Measure X)) l (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let R := (|C| + 1) / (ε / 3)
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : C / R < ε / 3 := by
    rw [div_lt_iff₀ hR, mul_comm, show R * (ε / 3) = |C| + 1 from
      div_mul_cancel₀ _ (by positivity)]
    linarith [le_abs_self C]
  have hc := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (clipped hf hR)).continuousAt.tendsto.comp hμ
  filter_upwards [Metric.tendsto_nhds.1 hc (ε / 3) (by positivity)] with i hi
  have h₁ := abs_integral_sub_clipped (μs i) hf hR (hb i).1 (hb i).2
  have h₂ := abs_integral_sub_clipped μ hf hR hlim.1 hlim.2
  dsimp only [Function.comp_apply] at hi
  rw [Real.dist_eq] at hi ⊢
  rw [abs_lt] at hi ⊢
  rw [abs_le] at h₁ h₂
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hi.1, hi.2, hr]

end SigmaModel.EntropyMoments
