module

public import YMFlow.M1.Proofs.Cubes.Cont
public import YMFlow.M1.Proofs.Cubes.Face
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc01

/-!
# Cubes: the product Haar measure on the fields

Functions of the links of pairwise disjoint sets are independent under `haarField`; `Θ.pull` preserves
`haarField` (perm `= 1`); the Haar measure of `{v : |v c⁻¹| ≤ r}` does not depend on `c`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem measurable_dist (c : SU N) : Measurable fun v : SU N => absSU (v * c⁻¹) :=
  (Lib.Misc.continuous_absSU.comp (continuous_id.mul continuous_const)).measurable

/-- The Haar measure of `{v : |v c⁻¹| ≤ r}` does not depend on `c`. -/
theorem haar_ball (hright : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (c : SU N) (r : ℝ) :
    haarSU N {v | absSU (v * c⁻¹) ≤ r} = haarSU N {v | absSU v ≤ r} := by
  have hB : MeasurableSet {v : SU N | absSU v ≤ r} :=
    measurableSet_le Lib.Misc.continuous_absSU.measurable measurable_const
  have hm : Measurable fun v : SU N => v * c⁻¹ := continuous_id.mul continuous_const |>.measurable
  have := Measure.map_apply hm hB (μ := haarSU N)
  rw [hright] at this
  rw [this]
  rfl

/-- The integral over the fields of the indicator of `|U_e c⁻¹| ≤ r`. -/
theorem lintegral_ball (hright : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    (e : Link (Torus L)) (c : SU N) (r : ℝ) :
    ∫⁻ U, Set.indicator {v : SU N | absSU (v * c⁻¹) ≤ r} (fun _ => (1 : ℝ≥0∞)) (U e)
      ∂haarField L = haarSU N {v | absSU v ≤ r} := by
  have hS : MeasurableSet {v : SU N | absSU (v * c⁻¹) ≤ r} :=
    measurableSet_le (measurable_dist c) measurable_const
  have hmeas : Measurable fun v : SU N =>
      Set.indicator {v : SU N | absSU (v * c⁻¹) ≤ r} (fun _ => (1 : ℝ≥0∞)) v :=
    measurable_const.indicator hS
  have h1 := lintegral_map hmeas (measurable_pi_apply e) (μ := haarField (N := N) L)
  have h2 : (haarField (N := N) L).map (fun U => U e) = haarSU N :=
    (measurePreserving_eval (fun _ : Link (Torus L) => haarSU N) e).map_eq
  rw [h2] at h1
  rw [← h1, lintegral_indicator hS, setLIntegral_const, one_mul, haar_ball hright]

end YMFlow.M1.Cubes
