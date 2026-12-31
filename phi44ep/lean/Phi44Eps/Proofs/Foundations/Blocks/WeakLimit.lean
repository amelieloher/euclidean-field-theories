module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weak convergence and bounded second moments

If probability measures converge weakly, and the means of `F²` are bounded along the filter for a continuous function `F`, then the means of `F` converge. The proof
cuts `F` off at the height `K`; the error is at most `F²/K`.
-/

public section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs.Blocks

/-- `F` cut off at the heights `±K`. -/
private noncomputable def cut (K t : ℝ) : ℝ := max (-K) (min K t)

private theorem abs_cut_le {K : ℝ} (hK : 0 ≤ K) (t : ℝ) : |cut K t| ≤ K :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_sub_cut_le {K : ℝ} (hK : 0 < K) (t : ℝ) : |t - cut K t| ≤ t ^ 2 / K := by
  rw [le_div_iff₀ hK]
  unfold cut
  rcases le_total K t with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith
  rw [min_eq_right h]
  rcases le_total (-K) t with h' | h'
  · rw [max_eq_right h', sub_self, abs_zero, zero_mul]
    positivity
  · rw [max_eq_left h', abs_of_nonpos (by linarith)]
    nlinarith

/-- A continuous function with an integrable square is integrable for a finite measure. -/
theorem integrable_of_sq {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {F : E → ℝ}
    (hF : Continuous F) (h2 : Integrable (fun x => F x ^ 2) μ) : Integrable F μ := by
  refine ((integrable_const (1 : ℝ)).add h2).mono' hF.measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|F x| - 1), sq_abs (F x), abs_nonneg (F x)]

private theorem abs_integral_sub_cut_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {F : E → ℝ} (hF : Continuous F) (h2 : Integrable (fun x => F x ^ 2) μ) {K M : ℝ} (hK : 0 < K) (hM : ∫ x, F x ^ 2 ∂μ ≤ M) :
    |∫ x, F x ∂μ - ∫ x, cut K (F x) ∂μ| ≤ M / K := by
  have hc : Continuous fun x => cut K (F x) := by unfold cut; fun_prop
  have hci : Integrable (fun x => cut K (F x)) μ :=
    (integrable_const K).mono' hc.measurable.aestronglyMeasurable (Eventually.of_forall fun x => abs_cut_le hK.le _)
  rw [← integral_sub (integrable_of_sq hF h2) hci]
  calc |∫ x, (F x - cut K (F x)) ∂μ| ≤ ∫ x, |F x - cut K (F x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, F x ^ 2 / K ∂μ := integral_mono ((integrable_of_sq hF h2).sub hci).abs (h2.div_const K) fun x => abs_sub_cut_le hK _
    _ = (∫ x, F x ^ 2 ∂μ) / K := integral_div _ _
    _ ≤ M / K := by gcongr

/-- **Weak convergence with bounded means of `F²`** gives the convergence of the means of `F`. The filter is arbitrary. -/
theorem tendsto_integral_of_sq_bound {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι}
    {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E} (hw : Tendsto μ l (𝓝 ν)) {F : E → ℝ} (hF : Continuous F) {M : ℝ}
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
  let G : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => cut K (F x)) (by unfold cut; fun_prop) K fun x => abs_cut_le hK.le _
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hw) G
  filter_upwards [hμ, (Metric.tendsto_nhds.1 hG) (e / 3) (by positivity)] with i hi hGi
  have h1 := abs_integral_sub_cut_le hF hi.1 hK (show _ ≤ M' from hi.2.trans ((le_max_left _ _).trans (le_max_right 1 _)))
  have h2 := abs_integral_sub_cut_le hF hν hK (show _ ≤ M' from (le_max_right M _).trans (le_max_right 1 _))
  have h3 : |∫ x, cut K (F x) ∂(μ i : Measure E) - ∫ x, cut K (F x) ∂(ν : Measure E)| < e / 3 := hGi
  rw [hMK] at h1 h2
  rw [Real.dist_eq]
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Phi44Eps.Proofs.Blocks
