module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weak convergence: unbounded functions, and convergence tested in a larger space

* `tendsto_integral_of_sq_bound`: if probability measures converge weakly and the means of `F²` are bounded, then the means of the continuous function `F` converge.
* `integrable_of_tendsto`: a bound of the means of a nonnegative continuous function passes to the weak limit.
* `tendsto_of_tendsto_map`: if `e` induces the topology and the images under `e` converge weakly to the image of `ν`, then the laws converge weakly to `ν`. The filter is
  arbitrary; the portmanteau theorem needs a countably generated one, and the neighbourhoods of the image of `ν` give it.
-/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace Phi44Eps.Proofs.Convergence

section Unbounded

variable {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- `F` cut off at the heights `±K`. -/
private noncomputable def cutoff (K t : ℝ) : ℝ := max (-K) (min K t)

private theorem abs_cutoff_le {K : ℝ} (hK : 0 ≤ K) (t : ℝ) : |cutoff K t| ≤ K :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_sub_cutoff_le {K : ℝ} (hK : 0 < K) (t : ℝ) : |t - cutoff K t| ≤ t ^ 2 / K := by
  rw [le_div_iff₀ hK]
  unfold cutoff
  rcases le_total K t with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith
  rw [min_eq_right h]
  rcases le_total (-K) t with h' | h'
  · rw [max_eq_right h', sub_self, abs_zero, zero_mul]
    positivity
  · rw [max_eq_left h', abs_of_nonpos (by linarith)]
    nlinarith

private theorem integrable_of_sq {μ : Measure E} [IsFiniteMeasure μ] {F : E → ℝ} (hF : Continuous F) (h2 : Integrable (fun x => F x ^ 2) μ) : Integrable F μ := by
  refine ((integrable_const (1 : ℝ)).add h2).mono' hF.measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|F x| - 1), sq_abs (F x), abs_nonneg (F x)]

private theorem abs_integral_sub_cutoff_le {μ : Measure E} [IsProbabilityMeasure μ] {F : E → ℝ} (hF : Continuous F) (h2 : Integrable (fun x => F x ^ 2) μ) {K M : ℝ}
    (hK : 0 < K) (hM : ∫ x, F x ^ 2 ∂μ ≤ M) : |∫ x, F x ∂μ - ∫ x, cutoff K (F x) ∂μ| ≤ M / K := by
  have hc : Continuous fun x => cutoff K (F x) := by unfold cutoff; fun_prop
  have hci : Integrable (fun x => cutoff K (F x)) μ :=
    (integrable_const K).mono' hc.measurable.aestronglyMeasurable (Eventually.of_forall fun x => abs_cutoff_le hK.le _)
  rw [← integral_sub (integrable_of_sq hF h2) hci]
  calc |∫ x, (F x - cutoff K (F x)) ∂μ| ≤ ∫ x, |F x - cutoff K (F x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, F x ^ 2 / K ∂μ := integral_mono ((integrable_of_sq hF h2).sub hci).abs (h2.div_const K) fun x => abs_sub_cutoff_le hK _
    _ = (∫ x, F x ^ 2 ∂μ) / K := integral_div _ _
    _ ≤ M / K := by gcongr

variable {l : Filter ι} {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E}

/-- **Weak convergence with bounded means of `F²`** gives the convergence of the means of `F`. The filter is arbitrary. -/
theorem tendsto_integral_of_sq_bound (hw : Tendsto μ l (𝓝 ν)) {F : E → ℝ} (hF : Continuous F) {M : ℝ}
    (hμ : ∀ᶠ i in l, Integrable (fun x => F x ^ 2) (μ i : Measure E) ∧ ∫ x, F x ^ 2 ∂(μ i : Measure E) ≤ M)
    (hν : Integrable (fun x => F x ^ 2) (ν : Measure E)) :
    Tendsto (fun i => ∫ x, F x ∂(μ i : Measure E)) l (𝓝 (∫ x, F x ∂(ν : Measure E))) := by
  rw [Metric.tendsto_nhds]
  intro e he
  set M' : ℝ := max 1 (max M (∫ x, F x ^ 2 ∂(ν : Measure E)))
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_left _ _)
  set K : ℝ := 3 * M' / e
  have hK : 0 < K := by positivity
  have hMK : M' / K = e / 3 := by simp only [K]; field_simp
  let G : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => cutoff K (F x)) (by unfold cutoff; fun_prop) K fun x => abs_cutoff_le hK.le _
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hw) G
  filter_upwards [hμ, (Metric.tendsto_nhds.1 hG) (e / 3) (by positivity)] with i hi hGi
  have h1 := abs_integral_sub_cutoff_le hF hi.1 hK (show _ ≤ M' from hi.2.trans ((le_max_left _ _).trans (le_max_right 1 _)))
  have h2 := abs_integral_sub_cutoff_le hF hν hK (show _ ≤ M' from (le_max_right M _).trans (le_max_right 1 _))
  have h3 : |∫ x, cutoff K (F x) ∂(μ i : Measure E) - ∫ x, cutoff K (F x) ∂(ν : Measure E)| < e / 3 := hGi
  rw [hMK] at h1 h2
  rw [Real.dist_eq]
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **Fatou's lemma for weak limits**: if the means of a nonnegative continuous function are bounded, the function is integrable under the limit. -/
theorem integrable_of_tendsto [l.NeBot] (hw : Tendsto μ l (𝓝 ν)) {F : E → ℝ} (hF : Continuous F) (h0 : ∀ x, 0 ≤ F x) {K : ℝ}
    (hμ : ∀ᶠ i in l, Integrable F (μ i : Measure E) ∧ ∫ x, F x ∂(μ i : Measure E) ≤ K) : Integrable F (ν : Measure E) := by
  have hc : ∀ n : ℕ, Continuous fun x => min (F x) n := fun n => by fun_prop
  have hb : ∀ (n : ℕ) (x : E), ‖min (F x) n‖ ≤ n := fun n x => by
    rw [Real.norm_of_nonneg (le_min (h0 x) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  have hi : ∀ (n : ℕ) (ρ : ProbabilityMeasure E), Integrable (fun x => min (F x) n) (ρ : Measure E) := fun n ρ =>
    (integrable_const (n : ℝ)).mono' (hc n).measurable.aestronglyMeasurable (Eventually.of_forall (hb n))
  have h1 : ∀ n : ℕ, ∫ x, min (F x) n ∂(ν : Measure E) ≤ K := fun n => by
    refine le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hw (BoundedContinuousFunction.ofNormedAddCommGroup _ (hc n) n (hb n))) ?_
    filter_upwards [hμ] with i h
    exact (integral_mono (hi n (μ i)) h.1 fun x => min_le_left _ _).trans h.2
  have h2 : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (F x) n) ∂(ν : Measure E) ≤ ENNReal.ofReal K := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n ν) (Eventually.of_forall fun x => le_min (h0 x) (Nat.cast_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (h1 n)
  have h3 : Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (min (F x) n) ∂(ν : Measure E)) atTop (𝓝 (∫⁻ x, ENNReal.ofReal (F x) ∂(ν : Measure E))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => (hc n).measurable.ennreal_ofReal.aemeasurable) (Eventually.of_forall fun x m n hmn => ?_)
      (Eventually.of_forall fun x => ?_)
    · exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hmn))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈F x⌉₊] with n hn
      rw [min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))]
  refine ⟨hF.measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
  exact (le_of_tendsto' h3 h2).trans_lt ENNReal.ofReal_lt_top

end Unbounded

/-- **Weak convergence can be tested in a larger space.** -/
theorem tendsto_of_tendsto_map {E E' ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace E'] [MeasurableSpace E']
    [BorelSpace E'] [TopologicalSpace.PseudoMetrizableSpace E'] [TopologicalSpace.SeparableSpace E'] {e : E → E'} (he : IsInducing e) {l : Filter ι}
    {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E} (h : Tendsto (fun i => (μ i).map e) l (𝓝 (ν.map e))) : Tendsto μ l (𝓝 ν) := by
  let : PseudoMetricSpace E' := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E'
  have key : Tendsto (fun ρ : ProbabilityMeasure E => ρ) (comap (fun ρ : ProbabilityMeasure E => ρ.map e) (𝓝 (ν.map e))) (𝓝 ν) := by
    refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
    obtain ⟨G', hG', rfl⟩ := he.isOpen_iff.1 hG
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tendsto_comap (f := fun ρ : ProbabilityMeasure E => ρ.map e) (x := 𝓝 (ν.map e))) hG'
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_apply he.continuous.measurable hG'.measurableSet] using h1
  exact key.comp (tendsto_comap_iff.2 h)

end Phi44Eps.Proofs.Convergence
