module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Limits of score and Wick averages

Compact-uniform convergence of the integrands and a uniform second
moment allow integration against the moving laws in lines 2942–2952.
-/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Phi44.Proofs

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

private theorem bounded_movingAverages [CompleteSpace E] [SecondCountableTopology E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 ν)) {F : ℕ → E → ℝ} {f : E → ℝ}
    (hF : ∀ n, Continuous (F n)) (hf : Continuous f)
    {B : ℝ} (hB : 0 ≤ B) (hFn : ∀ n x, |F n x| ≤ B) (hfn : ∀ x, |f x| ≤ B)
    (ht : ∀ s : Set E, IsCompact s → TendstoUniformlyOn F f atTop s) :
    Tendsto (fun n => ∫ x, F n x ∂(μ n : Measure E)) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure E))) := by
  let G : E →ᵇ ℝ := ⟨⟨f, hf⟩, ⟨2 * B, fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith only [hfn x, hfn y])⟩⟩
  have hfix : Tendsto (fun n => ∫ x, f x ∂(μ n : Measure E)) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure E))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ G
  have hdiff : Tendsto (fun n => ∫ x, F n x - f x ∂(μ n : Measure E)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε / (4 * (B + 1))
    have hδ : 0 < δ := div_pos hε (by linarith only [hB])
    have hT := isTightMeasureSet_of_isCompact_closure hμ.isCompact_insert_range.closure
    obtain ⟨s, hs, hMass⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT (ENNReal.ofReal δ)
        (ENNReal.ofReal_pos.mpr hδ)
    have hMass' (n : ℕ) : (μ n : Measure E).real sᶜ ≤ δ := by
      have hh := hMass (μ n : Measure E) ⟨μ n, mem_insert_of_mem _ (mem_range_self n), rfl⟩
      exact (ENNReal.toReal_le_of_le_ofReal hδ.le hh)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht s hs) (ε / 2) (by positivity)] with n hn
    let D (x : E) := F n x - f x
    have hD : Integrable D (μ n : Measure E) := by
      refine (integrable_const (2 * B : ℝ)).mono' ((hF n).sub hf).aestronglyMeasurable ?_
      exact ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le
        ((abs_sub _ _).trans (by linarith only [hFn n x, hfn x]))
    have h₁ : ‖∫ x in s, D x ∂(μ n : Measure E)‖ ≤ (ε / 2) := by
      refine (norm_setIntegral_le_of_norm_le_const (C := ε / 2) (measure_lt_top _ _) fun x hx => ?_).trans ?_
      · simpa only [D, Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using (hn x hx).le
      · have hb : (μ n : Measure E).real s ≤ 1 := by
          simpa only [probReal_univ] using
            (measureReal_mono (μ := (μ n : Measure E)) (subset_univ s))
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (show 0 ≤ ε / 2 by positivity)
    have h₂ : ‖∫ x in sᶜ, D x ∂(μ n : Measure E)‖ ≤ (2 * B) * δ :=
      (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x _ =>
        (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans (by linarith only [hFn n x, hfn x]))).trans
        (mul_le_mul_of_nonneg_left (hMass' n) (by positivity))
    have hε' : (2 * B) * δ < ε / 2 := by
      dsimp only [δ]
      rw [← mul_div_assoc, div_lt_iff₀ (show 0 < 4 * (B + 1) by linarith only [hB])]
      linarith only [hε]
    rw [dist_zero_right, ← integral_add_compl hs.isClosed.measurableSet hD]
    exact (norm_add_le _ _).trans_lt (by linarith only [h₁, h₂, hε'])
  have htend := hdiff.add hfix
  simpa only [zero_add] using htend.congr' (.of_forall fun n => by
    have hi (g : E → ℝ) (hg : Continuous g) (hb : ∀ x, |g x| ≤ B) :
        Integrable g (μ n : Measure E) :=
      (integrable_const B).mono' hg.aestronglyMeasurable
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))
    rw [integral_sub (hi _ (hF n) (hFn n)) (hi _ hf hfn), sub_add_cancel])

private def clip (R x : ℝ) := min R (max (-R) x)

private theorem abs_clip {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R := by
  exact abs_le.2 ⟨le_min (by linarith only [hR]) (le_max_left _ _), min_le_left _ _⟩

private theorem abs_sub_clip_le {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |x - clip R x| ≤ x ^ 2 / R := by
  rw [le_div_iff₀ hR]
  by_cases hlo : x ≤ -R
  · rw [clip, max_eq_left hlo, min_eq_right (by linarith only [hR]),
      abs_of_nonpos (sub_nonpos.mpr hlo)]
    nlinarith only [mul_nonneg (show 0 ≤ -x from by linarith only [hlo, hR])
      (show 0 ≤ -x - R from by linarith only [hlo]), sq_nonneg R]
  · rw [clip, max_eq_right (le_of_not_ge hlo)]
    by_cases hhi : x ≤ R
    · rw [min_eq_right hhi, sub_self, abs_zero, zero_mul]
      exact sq_nonneg x
    · rw [min_eq_left (le_of_not_ge hhi), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hhi))]
      nlinarith only [mul_nonneg (show 0 ≤ x from by linarith only [hhi, hR])
        (show 0 ≤ x - R from by linarith only [hhi]), sq_nonneg R]

private theorem clip_lipschitz (R : ℝ) : LipschitzWith 1 (clip R) := by
  unfold clip
  simp_rw [min_comm R, max_comm (-R)]
  exact ((LipschitzWith.id (α := ℝ)).max_const (-R)).min_const R

private theorem integral_clip_error (μ : ProbabilityMeasure E) {f : E → ℝ}
    (hf : Continuous f) (hfi : Integrable (fun x => f x ^ 2) μ) {R : ℝ} (hR : 0 < R) :
    dist (∫ x, f x ∂(μ : Measure E)) (∫ x, clip R (f x) ∂(μ : Measure E))
      ≤ (∫ x, f x ^ 2 ∂(μ : Measure E)) / R := by
  have hclip : Integrable (fun x => clip R (f x)) μ :=
    (integrable_const R).mono' ((clip_lipschitz R).continuous.comp hf).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (abs_clip hR.le _))
  have hdiff : Integrable (fun x => f x - clip R (f x)) μ :=
    (hfi.div_const R).mono' (hf.sub ((clip_lipschitz R).continuous.comp hf)).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (abs_sub_clip_le hR _))
  have hInt : Integrable f μ := by
    have he : f = fun x => (f x - clip R (f x)) + clip R (f x) := funext fun _ =>
      (sub_add_cancel _ _).symm
    rw [he]
    exact hdiff.add hclip
  rw [Real.dist_eq, ← integral_sub hInt hclip, ← integral_div]
  exact abs_integral_le_integral_abs.trans
    (integral_mono hdiff.abs (hfi.div_const R) fun x => abs_sub_clip_le hR (f x))

/-- Weak convergence against tests converging uniformly on compact sets,
with a uniform square-moment bound for the moving tests and their limit.
The bound for the fixed test is only needed under the limiting law. -/
public theorem criticalFlow_movingAverages [CompleteSpace E] [SecondCountableTopology E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 ν)) {F : ℕ → E → ℝ} {f : E → ℝ}
    (hF : ∀ n, Continuous (F n)) (hf : Continuous f)
    (ht : ∀ s : Set E, IsCompact s → TendstoUniformlyOn F f atTop s)
    (hFi : ∀ n, Integrable (fun x => F n x ^ 2) (μ n))
    (hfi : Integrable (fun x => f x ^ 2) ν) {B : ℝ}
    (hFn : ∀ n, (∫ x, F n x ^ 2 ∂(μ n : Measure E)) ≤ B)
    (hfn : (∫ x, f x ^ 2 ∂(ν : Measure E)) ≤ B) :
    Tendsto (fun n => ∫ x, F n x ∂(μ n : Measure E)) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure E))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hB := (integral_nonneg (fun x => sq_nonneg (f x))).trans hfn
  let R := 4 * (B + 1) / ε
  have hR : 0 < R := div_pos (by linarith only [hB]) hε
  have hBR : B / R < ε / 4 := by
    rw [div_lt_iff₀ hR, show (ε / 4) * R = B + 1 by dsimp only [R]; field_simp]
    linarith
  let G (n : ℕ) (x : E) := clip R (F n x)
  let g (x : E) := clip R (f x)
  have hc : ∀ s : Set E, IsCompact s → TendstoUniformlyOn G g atTop s := by
    intro s hs
    exact (clip_lipschitz R).uniformContinuous.comp_tendstoUniformlyOn (ht s hs)
  have hh := bounded_movingAverages hμ (fun n => (clip_lipschitz R).continuous.comp (hF n))
    ((clip_lipschitz R).continuous.comp hf) hR.le (fun n x => abs_clip hR.le (F n x))
    (fun x => abs_clip hR.le (f x)) hc
  filter_upwards [Metric.tendsto_nhds.mp hh (ε / 2) (by positivity)] with n hn
  have he₁ := (integral_clip_error (μ n) (hF n) (hFi n) hR).trans
    (div_le_div_of_nonneg_right (hFn n) hR.le)
  have he₂ := (integral_clip_error ν hf hfi hR).trans (div_le_div_of_nonneg_right hfn hR.le)
  let a := ∫ x, F n x ∂(μ n : Measure E)
  let b := ∫ x, G n x ∂(μ n : Measure E)
  let c := ∫ x, g x ∂(ν : Measure E)
  let d := ∫ x, f x ∂(ν : Measure E)
  change dist a b ≤ _ at he₁
  change dist d c ≤ _ at he₂
  change dist b c < _ at hn
  rw [dist_comm d c] at he₂
  exact (dist_triangle4 a b c d).trans_lt (by linarith only [he₁, he₂, hn, hBR])

end Phi44.Proofs
