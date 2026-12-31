module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Rescaling the interval in Lemma 5.2

An integrated drift on a shrinking time interval converges after division by the interval length
when the rescaled integrands are bounded and converge almost everywhere.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

namespace KPZ.HelfferSjostrand.Source

private theorem rescale_qmp {T : ℝ} (hT : 0 < T) :
    Measure.QuasiMeasurePreserving (fun u : ℝ => T * u)
      (volume.restrict (Ioc 0 1)) (volume.restrict (Icc 0 T)) := by
  have hm : Measurable (fun u : ℝ => T * u) := measurable_const.mul measurable_id
  have hpre : (fun u : ℝ => T * u) ⁻¹' Icc 0 T = Icc 0 1 := by
    ext u
    change (0 ≤ T * u ∧ T * u ≤ T) ↔ (0 ≤ u ∧ u ≤ 1)
    rw [mul_nonneg_iff_of_pos_left hT, show T * u ≤ T ↔ u ≤ 1 from by
      conv_lhs => rhs; rw [← mul_one T]
      exact mul_le_mul_iff_right₀ hT]
  refine ⟨hm, ?_⟩
  apply Measure.AbsolutelyContinuous.trans (Measure.absolutelyContinuous_of_le
    (Measure.map_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hm))
  rw [← hpre, ← Measure.restrict_map hm measurableSet_Icc, Real.map_volume_mul_left hT.ne',
    Measure.restrict_smul]
  exact Measure.smul_absolutelyContinuous

/-- Bounded convergence for the normalized time integral in the drift of (2.6). -/
public theorem averaged_drift_tendsto {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → ℝ} (hT : ∀ n, 0 < T n)
    (D : ℕ → ℝ → Ω → ℝ) (c B : ℝ)
    (hi : ∀ n, Integrable (fun p : ℝ × Ω => D n p.1 p.2)
      ((volume.restrict (Icc 0 (T n))).prod P))
    (hb : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ n, ∀ᵐ ω ∂P, ‖D n (T n * u) ω‖ ≤ B)
    (hc : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ᵐ ω ∂P,
      Tendsto (fun n => D n (T n * u) ω) atTop (𝓝 c)) :
    Tendsto (fun n => (T n)⁻¹ * ∫ t in (0 : ℝ)..T n, ∫ ω, D n t ω ∂P) atTop (𝓝 c) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let F (n : ℕ) (u : ℝ) := ∫ ω, D n (T n * u) ω ∂P
  have hq (n : ℕ) := rescale_qmp (hT n)
  have hFi (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (hi n).integral_prod_left.aestronglyMeasurable.comp_quasiMeasurePreserving (hq n)
  have hD (n : ℕ) : ∀ᵐ u ∂μ, Integrable (D n (T n * u)) P :=
    (hq n).ae (hi n).prod_right_ae
  have hμ : μ.real univ = 1 := by simp [μ, Measure.real, Real.volume_Ioc]
  have hlim : Tendsto (fun n => ∫ u, F n u ∂μ) atTop (𝓝 c) := by
    have he : (∫ _ : ℝ, c ∂μ) = c := by rw [integral_const, hμ, one_smul]
    rw [← he]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall hFi) (Eventually.of_forall fun n => ?_) (integrable_const B) ?_
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu
      simpa only [F, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (hb u hu n)
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
        ae_all_iff.2 hD] with u hu huI
      have he : (∫ _ : Ω, c ∂P) = c := by rw [integral_const, probReal_univ, one_smul]
      rw [← he]
      exact tendsto_integral_filter_of_dominated_convergence (fun _ => B)
        (Eventually.of_forall fun n => (huI n).aestronglyMeasurable)
        (Eventually.of_forall (hb u hu)) (integrable_const B) (hc u hu)
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  rw [← intervalIntegral.integral_of_le zero_le_one]
  change (∫ u in (0 : ℝ)..1, (fun t => ∫ ω, D n t ω ∂P) (T n * u)) = _
  simpa only [mul_zero, mul_one, smul_eq_mul] using
    intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun t => ∫ ω, D n t ω ∂P) (hT n).ne'

end KPZ.HelfferSjostrand.Source
