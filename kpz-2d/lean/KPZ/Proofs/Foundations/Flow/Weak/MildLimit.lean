module

public import KPZ.Proofs.Foundations.Flow.Weak.MildHeat
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KPZ.Proofs.Common.Noise
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Contraction

/-!
# Removing the positive heat regularization

Heat averages of bounded continuous functions converge at every nonnegative
heat time. Finite support in time and the cell volume give dominated
convergence in the white-noise test space.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations

open HeightHeat

/-- Continuity of a heat convolution at positive time. -/
public theorem flowMild_heat_tendsto {f : Plane → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ y, |f y| ≤ B) {u : ℝ} {a : ℕ → ℝ}
    (hu : 0 < u) (ha : ∀ n, 0 < a n) (hlim : Tendsto a atTop (𝓝 u)) (x : Plane) :
    Tendsto (fun n => heatAverage (a n) f x) atTop (𝓝 (heatAverage u f x)) := by
  obtain ⟨V, hV, _, hVt⟩ := flowMild_heat_extension hf hB
  have ht := (hV.continuousAt (x := (u, x))).tendsto.comp (hlim.prodMk_nhds tendsto_const_nhds)
  simpa only [Function.comp_def, hVt u hu, hVt (a _) (ha _)] using ht

/-- At time zero the regularized terminal average converges to the height. -/
public theorem flowMild_heat_tendsto_zero {f : Plane → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ y, |f y| ≤ B) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hlim : Tendsto a atTop (𝓝 0)) (x : Plane) :
    Tendsto (fun n => heatAverage (a n) f x) atTop (𝓝 (f x)) := by
  obtain ⟨V, hV, hV₀, hVt⟩ := flowMild_heat_extension hf hB
  have ht := (hV.continuousAt (x := (0, x))).tendsto.comp (hlim.prodMk_nhds tendsto_const_nhds)
  simpa only [Function.comp_def, hV₀, hVt (a _) (ha _)] using ht

/-- Convergence of the regularized tests implies convergence in the noise Hilbert space. -/
public theorem flowMild_noise_limit {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    {r t v : ℝ} {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hlim : Tendsto a atTop (𝓝 0))
    (x : Plane) {g : NoiseSpace l} {G : ℕ → NoiseSpace l}
    (hg : g =ᵐ[spaceTimeMeasure l] fun p => (Icc r t).indicator 1 p.1 * Real.sqrt v *
        heatAverage (t - p.1) (fun y => f (y - p.2)) x)
    (hG : ∀ n, G n =ᵐ[spaceTimeMeasure l] fun p => (Icc r t).indicator 1 p.1 * Real.sqrt v *
        heatAverage (t + a n - p.1) (fun y => f (y - p.2)) x) :
    Tendsto G atTop (𝓝 g) := by
  let μ := spaceTimeMeasure l
  let S := Icc r t ×ˢ (univ : Set Plane)
  let D (n : ℕ) := G n - g
  let C := 2 * Real.sqrt v * B
  have hB₀ := (abs_nonneg _).trans (hB 0)
  have hc : 0 ≤ C := by dsimp only [C]; positivity
  have hn : ∀ᵐ p ∂μ, p.1 ≠ t := by
    have H : μ ({t} ×ˢ (univ : Set Plane)) = 0 := by
      dsimp only [μ]
      rw [KPZ.spaceTimeMeasure_eq, Measure.prod_prod, measure_singleton, zero_mul]
    refine ae_iff.2 ?_
    rw [show {p : ℝ × Plane | ¬ (p.1 ≠ t)} = {t} ×ˢ (univ : Set Plane) from by
      ext p; simp]
    exact H
  have hS : μ S ≠ ⊤ := by
    have hcell := (measure_mono (KPZ.cell_subset_ball hl hlt)).trans_lt
      (measure_closedBall_lt_top (μ := (volume : Measure Plane)))
    dsimp only [S, μ]
    rw [KPZ.spaceTimeMeasure_eq, Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top isCompact_Icc.measure_lt_top.ne hcell.ne
  have hDom : Integrable (S.indicator (fun _ => C ^ 2)) μ :=
    (integrableOn_const hS).integrable_indicator (measurableSet_Icc.prod MeasurableSet.univ)
  have hsq : Tendsto (fun n => ∫ p, (D n p) ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (α := ℝ × Plane) (G := ℝ) (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun n =>
      ((Lp.aestronglyMeasurable (D n)).pow 2)) (Eventually.of_forall fun n => ?_) hDom ?_
    · filter_upwards [hn, hg, hG n, Lp.coeFn_sub (G n) g] with p hp hg' hG' hD
      have hh : D n p = G n p - g p := by simpa only [D, Pi.sub_apply] using hD
      rw [hh, hg', hG']
      by_cases hpt : p.1 ∈ Icc r t
      · have ht := lt_of_le_of_ne hpt.2 hp
        rw [indicator_of_mem (show p ∈ S from ⟨hpt, mem_univ _⟩), indicator_of_mem hpt, Pi.one_apply,
          one_mul, Real.norm_of_nonneg (sq_nonneg _)]
        have hf' : Measurable (fun y => f (y - p.2)) := hf.measurable.comp (measurable_id.sub_const _)
        have hI₀ := KPZ.Foundations.HeightHeat.heatAverage_abs_bound hf' (fun y => hB (y - p.2))
          (sub_pos.mpr ht) x
        have hI₁ := KPZ.Foundations.HeightHeat.heatAverage_abs_bound (s := t + a n - p.1) hf'
          (fun y => hB (y - p.2)) (by linarith [ha n]) x
        conv_lhs => rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _) _ 2
        rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
        refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hI₁ hI₀))
          (Real.sqrt_nonneg v)).trans_eq ?_
        dsimp only [C]
        ring
      · simp only [indicator_of_notMem hpt, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0),
          norm_zero, indicator_of_notMem (fun h : p ∈ S => hpt h.1), le_rfl]
    · filter_upwards [hn, hg, ae_all_iff.2 hG,
        ae_all_iff.2 (fun n => Lp.coeFn_sub (G n) g)] with p hp hg' hG' hD
      have hh (n : ℕ) : D n p = G n p - g p := by simpa only [D, Pi.sub_apply] using hD n
      simp only [hh, hG', hg']
      by_cases hpt : p.1 ∈ Icc r t
      · have ht := lt_of_le_of_ne hpt.2 hp
        have htime : Tendsto (fun n => t + a n - p.1) atTop (𝓝 (t - p.1)) := by
          simpa only [add_zero] using (tendsto_const_nhds.add hlim).sub_const p.1
        have hheat := flowMild_heat_tendsto (hf.comp (continuous_id.sub continuous_const))
          (fun y => hB (y - p.2)) (sub_pos.mpr ht) (fun n => by linarith [ha n]) htime x
        have hdiff := (hheat.const_mul (Real.sqrt v)).sub_const
          (Real.sqrt v * heatAverage (t - p.1) (fun y => f (y - p.2)) x)
        simpa only [indicator_of_mem hpt, Pi.one_apply, one_mul, Function.comp_def, Pi.sub_apply, id_eq, sub_self,
          zero_pow (by decide : 2 ≠ 0)] using hdiff.pow 2
      · simp only [indicator_of_notMem hpt, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0)]
        exact tendsto_const_nhds
  have hnorm (n : ℕ) : ‖D n‖ ^ 2 = ∫ p, (D n p) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [μ, RCLike.inner_apply', conj_trivial, pow_two]
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have h := hsq.sqrt
  simp only [← hnorm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h
  exact h

/-- If the approximating noise evaluations have an almost sure limit, the
limit is the evaluation at the limiting test. -/
public theorem flowMild_noise_limit_ae {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {G : ℕ → NoiseSpace l} {g : NoiseSpace l}
    (hG : Tendsto G atTop (𝓝 g)) {Z : Ω → ℝ}
    (hZ : ∀ᵐ ω ∂P, Tendsto (fun n => ξ (G n) ω) atTop (𝓝 (Z ω))) :
    Z =ᵐ[P] ξ g := by
  let U := Noise.whiteNoiseToL2 hξ
  have ht : Tendsto (fun n => U (G n)) atTop (𝓝 (U g)) := U.continuous.continuousAt.tendsto.comp hG
  have hμ := tendstoInMeasure_of_tendsto_Lp ht
  have hμ' := (hμ.congr_left fun n => Noise.whiteNoiseToL2_ae_eval hξ (G n)).congr_right
    (Noise.whiteNoiseToL2_ae_eval hξ g)
  have hZμ := tendstoInMeasure_of_tendsto_ae
    (fun n => (hξ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    hZ
  exact tendstoInMeasure_ae_unique hZμ hμ'

end KPZ.Foundations
