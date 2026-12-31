module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Measure.Restrict
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import KPZ.Proofs.Common.CellDecomposition

/-!
# Volume of a short-distance event

For an arbitrary fixed position, the volume in one torus cell of a distance
constraint is bounded by the planar area of the ball. This controls each pair
in the exceptional set in Step 2 of the proof of Proposition 5.13.
-/

open Set MeasureTheory Metric
open scoped ENNReal

namespace KPZ.ContactSquare

public theorem volume_torus_close_le {l : ℝ≥0∞} (hl : 0 < l) (a : Plane) {r : ℝ}
    (hr : 0 < r) :
    (volume.restrict (cell l)) {x : Plane | torusNorm l (x - a) ≤ r} ≤
      ENNReal.ofReal (4 * Real.pi * r ^ 2) := by
  let S := {x : Plane | torusNorm l (x - a) ≤ r}
  let f : Plane → ℝ≥0∞ := (ball a (2 * r)).indicator 1
  have hS : MeasurableSet S :=
    measurableSet_le ((Metric.continuous_infDist_pt (lattice l)).measurable.comp
      (measurable_id.sub measurable_const)) measurable_const
  have hf : Measurable f := measurable_const.indicator measurableSet_ball
  have hp (x : Plane) : S.indicator (1 : Plane → ℝ≥0∞) x ≤ ∑' β : lattice l, f (x + β) := by
    by_cases hx : x ∈ S
    · have hlat : (lattice l).Nonempty := ⟨0, WeightAux.zero_mem_lattice l⟩
      obtain ⟨b, hb, hxb⟩ : ∃ b ∈ lattice l, dist (x - a) b < 2 * r :=
        (Metric.infDist_lt_iff hlat).1 (lt_of_le_of_lt hx (by linarith))
      let β : lattice l := ⟨-b, WeightAux.neg_mem_lattice hb⟩
      have hy : x + (β : Plane) ∈ ball a (2 * r) := by
        rw [mem_ball, dist_eq_norm] at *
        change ‖x + -b - a‖ < 2 * r
        convert hxb using 2
        abel
      rw [indicator_of_mem hx]
      have he : f (x + β) = 1 := indicator_of_mem hy _
      change (1 : ℝ≥0∞) ≤ _
      rw [← he]
      exact ENNReal.le_tsum (f := fun q : lattice l => f (x + q)) β
    · rw [indicator_of_notMem hx]
      exact zero_le
  calc
    _ = ∫⁻ x in cell l, S.indicator (1 : Plane → ℝ≥0∞) x :=
      (lintegral_indicator_one hS).symm
    _ ≤ ∫⁻ x in cell l, ∑' β : lattice l, f (x + β) := lintegral_mono hp
    _ = ∫⁻ x, f x := KPZ.lintegral_cell_tsum_translate hl hf
    _ = _ := by
      rw [lintegral_indicator_one measurableSet_ball, EuclideanSpace.volume_ball_fin_two]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end KPZ.ContactSquare
