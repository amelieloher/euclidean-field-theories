module

public import KPZ.Defs.Products
public import KPZ.Statements.PathMass
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The free law of the local test

The test in Step 2 of the proof of Lemma 9.10 starts uniformly in the initial unit disk,
has drift given by the index, and is restricted to the terminal unit disk. The free law
is written as a mixture of bridges with the Gaussian endpoint density.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.LocalTest

/-- The subprobability law of the two ends of the test path, with the terminal indicator. -/
@[expose] public noncomputable def testEnds (x u : Plane) : Measure (Plane × Plane) :=
  ((volume.restrict (Metric.closedBall x 1)).prod
    (volume.restrict (Metric.closedBall (x + (1 / 4 : ℝ) • u) 1))).withDensity
      (fun z => ENNReal.ofReal (heatKernel (1 / 4) (z.2 - z.1 - (1 / 4 : ℝ) • u) / Real.pi))

/-- The untruncated test mass on the central quarter of the unit interval. -/
@[expose] public noncomputable def testMass {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (x u : Plane) : Ω → ℝ≥0∞ :=
  mass η d v ξ (Set.Icc (t + 3 / 8) (t + 5 / 8)) (t + 3 / 8) (t + 5 / 8)
    (Kernel.const Ω (testEnds x u))

private theorem single_heatIntegral (y : Plane) :
    (∫⁻ z : Plane, ENNReal.ofReal (heatKernel (1 / 4) (z - y))) = 1 := by
  simp only [sub_eq_add_neg]
  exact (lintegral_add_right_eq_self (μ := volume)
    (fun z : Plane => ENNReal.ofReal (heatKernel (1 / 4) z)) (-y)).trans
      (resolvent_lintegral_heatKernel (by norm_num))

/-- The free path law has mass at most one, because the terminal indicator is at most one. -/
public theorem testEnds_le_one (x u : Plane) : testEnds x u Set.univ ≤ 1 := by
  have hw : Measurable (fun z : Plane × Plane =>
      ENNReal.ofReal (heatKernel (1 / 4) (z.2 - z.1 - (1 / 4 : ℝ) • u) / Real.pi)) := by
    unfold heatKernel
    fun_prop
  rw [testEnds, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ hw.aemeasurable]
  have h (y : Plane) : (∫⁻ z,
      ENNReal.ofReal (heatKernel (1 / 4) (z - y - (1 / 4 : ℝ) • u) / Real.pi)
      ∂volume.restrict (Metric.closedBall (x + (1 / 4 : ℝ) • u) 1)) ≤ ENNReal.ofReal Real.pi⁻¹ := by
    calc
      _ ≤ ∫⁻ z : Plane, ENNReal.ofReal
          (heatKernel (1 / 4) (z - y - (1 / 4 : ℝ) • u) / Real.pi) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal Real.pi⁻¹ := by
        have hK : Measurable (fun z : Plane =>
            ENNReal.ofReal (heatKernel (1 / 4) (z - (y + (1 / 4 : ℝ) • u)))) := by
          unfold heatKernel
          fun_prop
        have hEq (z : Plane) :
            ENNReal.ofReal (heatKernel (1 / 4) (z - y - (1 / 4 : ℝ) • u) / Real.pi) =
              ENNReal.ofReal Real.pi⁻¹ *
                ENNReal.ofReal (heatKernel (1 / 4) (z - (y + (1 / 4 : ℝ) • u))) := by
          rw [sub_sub, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
        simp only [hEq, lintegral_const_mul _ hK, single_heatIntegral, mul_one]
  calc
    _ ≤ ∫⁻ _ : Plane, ENNReal.ofReal Real.pi⁻¹ ∂volume.restrict (Metric.closedBall x 1) :=
      lintegral_mono h
    _ = 1 := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        EuclideanSpace.volume_closedBall_fin_two]
      norm_num
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), inv_mul_cancel₀ Real.pi_pos.ne',
        ENNReal.ofReal_one]

public instance testEnds_isFiniteMeasure (x u : Plane) : IsFiniteMeasure (testEnds x u) :=
  ⟨(testEnds_le_one x u).trans_lt ENNReal.one_lt_top⟩

/-- At the two ends of the middle half, a matching chord lies within distance two of the test
line. Its location at the first test time and its drift error are exactly the two match tests. -/
public theorem matched_ends (x u y₁ y₂ : Plane)
    (hx : ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • y₁ + y₂) - x‖ ≤ 1)
    (hu : ‖(2 : ℝ) • (y₂ - y₁) - u‖ ≤ 1) :
    ‖y₁ - (x - (1 / 8 : ℝ) • u)‖ ≤ 2 ∧ ‖y₂ - (x + (3 / 8 : ℝ) • u)‖ ≤ 2 := by
  let c := (4 : ℝ)⁻¹ • ((3 : ℝ) • y₁ + y₂) - x
  let w := (2 : ℝ) • (y₂ - y₁) - u
  change ‖c‖ ≤ 1 at hx
  change ‖w‖ ≤ 1 at hu
  have he₁ : y₁ - (x - (1 / 8 : ℝ) • u) = c - (1 / 8 : ℝ) • w := by
    dsimp [c, w]
    module
  have he₂ : y₂ - (x + (3 / 8 : ℝ) • u) = c + (3 / 8 : ℝ) • w := by
    dsimp [c, w]
    module
  rw [he₁, he₂]
  refine ⟨(norm_sub_le _ _).trans ?_, (norm_add_le _ _).trans ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    linarith
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
    linarith

end KPZ.LocalTest
