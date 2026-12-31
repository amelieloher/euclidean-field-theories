module

public import Phi44Eps.Statements.Foundations.FndB.GaussianFields
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Lipschitz maps and means under weak limits

The targets are `lipschitzMapsOfLaws` and `meansOfWeakLimit` (`paper/phi44eps.tex`, lines 7811 to 7815). Both use the portmanteau theorem. For the maps, a point of
`F⁻¹(G)` with `G` open has a neighbourhood that all but finitely many `F_n` map into `G`. For the means, the function is truncated at `±K`, with an error of at most
`f² / K`.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

/-! ### Lipschitz maps -/

/-- If `F_n → F` at every point with a common Lipschitz constant, then every point of `F⁻¹(G)`, `G` open, is inside `F_n⁻¹(G)` for all large `n`, with a neighbourhood
that does not depend on `n`. -/
private theorem lawLip_mem_iUnion {E E' : Type} [MetricSpace E] [MetricSpace E'] {Fs : ℕ → E → E'} {F : E → E'} {L : ℝ≥0} (hL : ∀ n, LipschitzWith L (Fs n))
    (hF : ∀ x, Tendsto (fun n => Fs n x) atTop (𝓝 (F x))) {G : Set E'} (hG : IsOpen G) :
    F ⁻¹' G ⊆ ⋃ N : ℕ, interior (⋂ n ≥ N, Fs n ⁻¹' G) := by
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hG (F x) hx
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hF x) (δ / 2) (half_pos hδ)
  have hL₁ : (0 : ℝ) < L + 1 := by positivity
  refine Set.mem_iUnion.mpr ⟨N, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ / 2 / (L + 1), by positivity, fun y hy => ?_⟩)⟩
  refine Set.mem_iInter₂.mpr fun n hn => hball ?_
  have h₁ : dist (Fs n y) (Fs n x) ≤ L * dist y x := (hL n).dist_le_mul y x
  have h₂ : dist y x * (L + 1) < δ / 2 := (lt_div_iff₀ hL₁).mp hy
  have h₃ := hN n hn
  have h₄ : 0 ≤ dist y x := dist_nonneg
  rw [Metric.mem_ball]
  linarith only [dist_triangle (Fs n y) (Fs n x) (F x), h₁, h₂, h₃, h₄]

theorem lipschitzMapsOfLaws : Phi44Eps.LipschitzMapsOfLaws.Stmt := by
  intro E E' _ _ _ _ _ _ _ _ μs μ Fs F L hμ hL hF
  have hFc : Continuous F := by
    refine (LipschitzWith.of_dist_le_mul (K := L) fun x y => ?_).continuous
    exact le_of_tendsto ((hF x).dist (hF y)) (Eventually.of_forall fun n => (hL n).dist_le_mul x y)
  refine ⟨hFc, tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_⟩
  rw [ProbabilityMeasure.map_apply' μ hFc.aemeasurable hG.measurableSet]
  have hmono : Monotone fun N : ℕ => interior (⋂ n ≥ N, Fs n ⁻¹' G) := fun N N' h =>
    interior_mono (Set.biInter_subset_biInter_left fun _ hn => le_trans h hn)
  refine (measure_mono (lawLip_mem_iUnion hL hF hG)).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun N => (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_interior).trans ?_
  refine liminf_le_liminf ((eventually_ge_atTop N).mono fun n hn => ?_)
  rw [ProbabilityMeasure.map_apply' (μs n) (hL n).continuous.aemeasurable hG.measurableSet]
  exact measure_mono (interior_subset.trans (Set.biInter_subset_of_mem hn))

/-! ### Means -/

/-- The truncation at `±K` changes `t` by at most `t² / K`. -/
private theorem lawMean_trunc_le {K : ℝ} (hK : 0 < K) (t : ℝ) : |t - max (-K) (min t K)| ≤ t ^ 2 / K := by
  rw [le_div_iff₀ hK]
  rcases le_total t K with h | h
  · rcases le_total (-K) t with h' | h'
    · rw [min_eq_left h, max_eq_right h', sub_self, abs_zero, zero_mul]
      positivity
    · rw [min_eq_left h, max_eq_left h', abs_of_nonpos (by linarith only [h'])]
      nlinarith only [h', hK, sq_nonneg (t + K)]
  · rw [min_eq_right h, max_eq_right (by linarith only [hK]), abs_of_nonneg (by linarith only [h])]
    nlinarith only [h, hK, sq_nonneg (t - K)]

variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The truncated function, continuous and bounded. -/
private noncomputable def lawMeanTrunc (f : E → ℝ) (hf : Continuous f) (K : ℝ) (hK : 0 < K) : BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-K) (min (f x) K)) (continuous_const.max (hf.min continuous_const)) K fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith only [hK]) (min_le_right _ _)⟩

private theorem lawMean_error (ν : Measure E) [IsProbabilityMeasure ν] {f : E → ℝ} (hf : Continuous f) {M K : ℝ} (hK : 0 < K)
    (h : ∫⁻ x, .ofReal (f x ^ 2) ∂ν ≤ .ofReal M) : |∫ x, f x ∂ν - ∫ x, lawMeanTrunc f hf K hK x ∂ν| ≤ max M 0 / K := by
  have hsq : Integrable (fun x => f x ^ 2) ν :=
    ⟨(hf.pow 2).measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg (f x))).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  have hint : Integrable f ν := by
    refine ((integrable_const (1 : ℝ)).add hsq).mono' hf.measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith only [sq_abs (f x), sq_nonneg (|f x| - 1), sq_nonneg (f x)]
  have hM : ∫ x, f x ^ 2 ∂ν ≤ max M 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (f x)) hsq.1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq ENNReal.toReal_ofReal'
  have htr : Integrable (fun x => lawMeanTrunc f hf K hK x) ν := (lawMeanTrunc f hf K hK).integrable ν
  rw [← integral_sub hint htr]
  calc |∫ x, (f x - lawMeanTrunc f hf K hK x) ∂ν| ≤ ∫ x, |f x - lawMeanTrunc f hf K hK x| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ x, f x ^ 2 / K ∂ν := integral_mono (hint.sub htr).abs (hsq.div_const K) fun x => lawMean_trunc_le hK (f x)
    _ = (∫ x, f x ^ 2 ∂ν) / K := integral_div K _
    _ ≤ max M 0 / K := div_le_div_of_nonneg_right hM hK.le

theorem meansOfWeakLimit : Phi44Eps.MeansOfWeakLimit.Stmt := by
  intro E _ _ _ _ μs μ f M hμ hf hM
  have hlim : ∫⁻ x, .ofReal (f x ^ 2) ∂(μ : Measure E) ≤ .ofReal M := by
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (hf.pow 2) (fun x => sq_nonneg (f x))
      fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG).trans ?_
    exact (liminf_le_liminf (Eventually.of_forall hM)).trans_eq (liminf_const _)
  refine ⟨hlim, Metric.tendsto_atTop.mpr fun δ hδ => ?_⟩
  have hB : 0 ≤ max M 0 := le_max_right M 0
  obtain ⟨K, hK, hKδ⟩ : ∃ K : ℝ, 0 < K ∧ max M 0 / K < δ / 3 := by
    refine ⟨max M 0 / (δ / 3) + 1, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ (by positivity)]
    linarith only [hδ]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (lawMeanTrunc f hf K hK)) (δ / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h₁ := abs_le.mp (lawMean_error (μs n : Measure E) hf hK (hM n))
  have h₂ := abs_le.mp (lawMean_error (μ : Measure E) hf hK hlim)
  have h₃ := hN n hn
  rw [Real.dist_eq, abs_lt] at h₃ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, hKδ]

end Phi44Eps.Proofs
