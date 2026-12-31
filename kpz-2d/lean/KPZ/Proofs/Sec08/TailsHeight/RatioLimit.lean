module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of the truncated quotient

The quotient in Step 3 of the proof of Lemma 8.2 has denominator bounded below by
a positive constant for each fixed position and level. The numerator and
the integral in the denominator can therefore be approximated in (L^1).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KPZ.TailsHeight

/-- A positive lower bound on the denominator allows separate (L^1) limits. -/
public theorem tendsto_integral_truncated_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {w b : ℕ → Ω → ℝ} {w₀ b₀ : Ω → ℝ}
    (hw : ∀ n, Integrable (w n) P) (hw₀ : Integrable w₀ P)
    (hb : ∀ n, Measurable (b n)) (hb₀ : Measurable b₀)
    (hwlim : Tendsto (fun n => ∫ ω, |w n ω - w₀ ω| ∂P) atTop (𝓝 0))
    (hblim : Tendsto (fun n => ∫ ω, |b n ω - b₀ ω| ∂P) atTop (𝓝 0))
    (hbi : ∀ n, Integrable (fun ω => |b n ω - b₀ ω|) P) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => ∫ ω, w n ω / max r (b n ω) ∂P) atTop
      (𝓝 (∫ ω, w₀ ω / max r (b₀ ω) ∂P)) := by
  let R (t : Ω → ℝ) (u : Ω → ℝ) := fun ω => u ω / max r (t ω)
  have hbound (t u : Ω → ℝ) (ω : Ω) : ‖R t u ω‖ ≤ ‖u ω‖ / r := by
    change ‖u ω / max r (t ω)‖ ≤ ‖u ω‖ / r
    rw [norm_div, Real.norm_of_nonneg (hr.le.trans (le_max_left _ _))]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hr (le_max_left _ _)
  have hi {t u : Ω → ℝ} (ht : Measurable t) (hu : Integrable u P) : Integrable (R t u) P :=
    (hu.norm.div_const r).mono'
      (by
        simp only [R, div_eq_mul_inv]
        exact hu.aestronglyMeasurable.mul ((measurable_const.max ht).inv.aestronglyMeasurable))
      (ae_of_all _ (hbound t u))
  have hs : Tendsto (fun n => ∫ ω, R (b n) w₀ ω ∂P) atTop (𝓝 (∫ ω, R b₀ w₀ ω ∂P)) := by
    have hLp : Tendsto (fun n => eLpNorm (b n - b₀) 1 P) atTop (𝓝 0) := by
      have he (n : ℕ) : eLpNorm (b n - b₀) 1 P = ENNReal.ofReal (∫ ω, |b n ω - b₀ ω| ∂P) := by
        rw [eLpNorm_one_eq_lintegral_enorm (((hb n).sub hb₀).aestronglyMeasurable), ofReal_integral_eq_lintegral_ofReal (hbi n)
          (ae_of_all _ fun ω => abs_nonneg _)]
        exact lintegral_congr fun ω => (ofReal_norm (b n ω - b₀ ω)).symm
      simp only [he]
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hblim
    have hm := tendstoInMeasure_of_tendsto_eLpNorm (μ := P) (p := 1) (f := b) (g := b₀)
      one_ne_zero hLp
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, _, hms⟩ := (hm.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, tendsto_integral_of_dominated_convergence (fun ω => ‖w₀ ω‖ / r)
      (fun _ => (hi (hb _) hw₀).aestronglyMeasurable) (hw₀.norm.div_const r)
      (fun _ => ae_of_all _ (hbound _ _)) ?_⟩
    filter_upwards [hms] with ω hω
    exact tendsto_const_nhds.div (tendsto_const_nhds.max hω)
      (ne_of_gt (hr.trans_le (le_max_left _ _)))
  have ht : Tendsto (fun n => (∫ ω, R (b n) (w n) ω ∂P) - ∫ ω, R (b n) w₀ ω ∂P) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => (∫ ω, |w n ω - w₀ ω| ∂P) / r) atTop (𝓝 0) := by
      simpa only [zero_div] using hwlim.div_const r
    refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hh
    rw [← integral_sub (hi (hb n) (hw n)) (hi (hb n) hw₀), ← integral_div]
    refine (norm_integral_le_integral_norm (fun ω => R (b n) (w n) ω - R (b n) w₀ ω)).trans ?_
    apply integral_mono_ae (((hi (hb n) (hw n)).sub (hi (hb n) hw₀)).norm)
      (((hw n).sub hw₀).norm.div_const r)
    exact ae_of_all _ fun ω => by
      change ‖w n ω / max r (b n ω) - w₀ ω / max r (b n ω)‖ ≤ _
      rw [← sub_div]
      exact hbound (b n) (w n - w₀) ω
  have hh := ht.add hs
  simpa only [sub_add_cancel, zero_add, R] using hh

end KPZ.TailsHeight
