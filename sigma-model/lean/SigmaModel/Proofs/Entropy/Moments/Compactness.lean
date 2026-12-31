module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Compactness under a uniform first moment, P2:L5424. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SigmaModel.EntropyMoments

/-- A sequence of probability measures on a proper metric normed group
with uniformly bounded first moments has a weakly convergent subsequence. -/
theorem subseq_of_first_moment {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : ℕ → ProbabilityMeasure X) {C : ℝ}
    (hM : ∀ j, Integrable (fun x => ‖x‖) (μ j).toMeasure ∧
      (∫ x, ‖x‖ ∂(μ j).toMeasure) ≤ C) :
    ∃ ξ : ProbabilityMeasure X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ξ) := by
  have ht : IsTightMeasureSet {((ρ : ProbabilityMeasure X) : Measure X) | ρ ∈ range μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases htop : ε = ∞
    · exact ⟨∅, isCompact_empty, fun _ _ => by simp [htop]⟩
    let R := (|C| + 1) / ε.toReal
    have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    have hR : 0 < R := by dsimp [R]; positivity
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨ρ, ⟨j, rfl⟩, rfl⟩
    have hmeas : Measurable (fun x : X => ENNReal.ofReal ‖x‖) := by fun_prop
    calc
      _ ≤ (μ j).toMeasure {x | ENNReal.ofReal R ≤ ENNReal.ofReal ‖x‖} := by
        apply measure_mono
        intro x hx
        have hx' : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        exact ENNReal.ofReal_le_ofReal hx'.le
      _ ≤ (∫⁻ x, ENNReal.ofReal ‖x‖ ∂(μ j).toMeasure) / ENNReal.ofReal R :=
        meas_ge_le_lintegral_div hmeas.aemeasurable (ENNReal.ofReal_pos.mpr hR).ne'
          ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C / ENNReal.ofReal R := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hM j).1
          (Eventually.of_forall fun _ => norm_nonneg _)]
        gcongr
        exact (hM j).2
      _ = ENNReal.ofReal (C / R) := (ENNReal.ofReal_div_of_pos hR).symm
      _ ≤ ε := by
        rw [← ENNReal.ofReal_toReal htop]
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hR]
        have hRe : R * ε.toReal = |C| + 1 := div_mul_cancel₀ _ he.ne'
        nlinarith [le_abs_self C]
  obtain ⟨ξ, _, φ, hφ, hξ⟩ :=
    (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
      (fun j => subset_closure (mem_range_self j))
  exact ⟨ξ, φ, hφ, hξ⟩

end SigmaModel.EntropyMoments
