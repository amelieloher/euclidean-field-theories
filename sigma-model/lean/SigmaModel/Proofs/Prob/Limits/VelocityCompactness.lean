module

public import SigmaModel.Statements.Prob.Limits
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # ProbVelocityCompactness, P2:L3184–3188

Uniform second moments give tightness on compact spins times a finite-dimensional
velocity space. Prokhorov's theorem then yields the subsequential limit.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SigmaModel

theorem ProbVelocityCompactness.proof : ProbVelocityCompactness.Stmt := by
  intro X E _ _ _ _ _ _ _ _ _ μ C hC hM
  have ht : IsTightMeasureSet {((ρ : ProbabilityMeasure (X × E)) : Measure (X × E)) |
      ρ ∈ range μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases he_top : ε = ∞
    · exact ⟨∅, isCompact_empty, fun _ _ => by simp [he_top]⟩
    let R : ℝ := (C.toReal + 1) / ε.toReal
    have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' he_top
    have hR : 0 < R := by dsimp [R]; positivity
    refine ⟨univ ×ˢ Metric.closedBall (0 : E) (Real.sqrt R),
      isCompact_univ.prod (isCompact_closedBall _ _), ?_⟩
    rintro _ ⟨ρ, ⟨m, rfl⟩, rfl⟩
    have hm : Measurable (fun z : X × E => ENNReal.ofReal (‖z.2‖ ^ 2)) := by
      fun_prop
    calc
      _ ≤ (μ m : Measure (X × E)) {z | ENNReal.ofReal R ≤ ENNReal.ofReal (‖z.2‖ ^ 2)} := by
        apply measure_mono
        intro z hz
        have hz' : Real.sqrt R < ‖z.2‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hz
        apply ENNReal.ofReal_le_ofReal
        nlinarith [Real.sq_sqrt hR.le, Real.sqrt_nonneg R, norm_nonneg z.2]
      _ ≤ (∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(μ m : Measure (X × E))) /
            ENNReal.ofReal R :=
        meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_pos.mpr hR).ne'
          ENNReal.ofReal_ne_top
      _ ≤ C / ENNReal.ofReal R := by gcongr; exact hM m
      _ = ENNReal.ofReal (C.toReal / R) := by
        rw [ENNReal.ofReal_div_of_pos hR, ENNReal.ofReal_toReal hC.ne]
      _ ≤ ε := by
        rw [← ENNReal.ofReal_toReal he_top]
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hR]
        dsimp [R]
        rw [mul_comm ε.toReal, div_mul_cancel₀ _ he.ne']
        linarith
  obtain ⟨ν, _, k, hk, hν⟩ :=
    (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
      (fun m => subset_closure (mem_range_self m))
  exact ⟨ν, k, hk, hν⟩

end SigmaModel
