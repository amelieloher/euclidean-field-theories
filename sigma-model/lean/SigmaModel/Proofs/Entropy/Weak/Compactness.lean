module

public import SigmaModel.Statements.Entropy.Moments
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compactness from a uniform first moment
P2:L5424, for EntropyMeanTransport.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SigmaModel.EntropyWeak

/-- A uniformly bounded first moment makes probability laws on a proper normed
group relatively compact in the weak topology. -/
theorem tight_of_moment_bound {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : ℕ → ProbabilityMeasure E)
    (B : ℝ≥0∞) (hBfin : B ≠ ∞)
    (hB : ∀ j, (∫⁻ x, ‖x‖ₑ ∂(μ j).toMeasure) ≤ B) :
    IsCompact (closure (range μ)) := by
  refine isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_)
  obtain ⟨c, hc, hcB⟩ := ENNReal.exists_pos_mul_lt hBfin hε.ne'
  let t := min c 1
  have ht : 0 < t := lt_min hc zero_lt_one
  have htfin : t ≠ ∞ := ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  let R := t⁻¹
  have hR : 0 < R := ENNReal.inv_pos.mpr htfin
  have hRfin : R ≠ ∞ := ENNReal.inv_ne_top.mpr ht.ne'
  refine ⟨Metric.closedBall 0 R.toReal, isCompact_closedBall _ _, ?_⟩
  rintro ρ ⟨_, ⟨j, rfl⟩, rfl⟩
  calc
    _ ≤ (μ j).toMeasure {x | R ≤ ‖x‖ₑ} := by
      apply measure_mono
      intro x hx
      have hx' : R.toReal < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      change R ≤ ‖x‖ₑ
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hRfin]
      exact ENNReal.ofReal_le_ofReal hx'.le
    _ ≤ (∫⁻ x, ‖x‖ₑ ∂(μ j).toMeasure) / R :=
      meas_ge_le_lintegral_div measurable_enorm.aemeasurable hR.ne' hRfin
    _ ≤ B / R := by gcongr; exact hB j
    _ = t * B := by simp [R, div_eq_mul_inv, mul_comm]
    _ ≤ c * B := mul_le_mul' (min_le_left _ _) le_rfl
    _ ≤ ε := hcB.le

end SigmaModel.EntropyWeak
