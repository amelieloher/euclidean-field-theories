module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The periodic cell

Cell membership is a coordinate bound. Each coordinate hyperplane has volume zero.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ

open Metric

/-- Membership in the finite cell is a strict bound on both coordinates. -/
theorem cell_mem_iff {l : ℝ≥0∞} (hl : l ≠ ⊤) (hl' : 0 < l.toReal) (x : Plane) :
    x ∈ cell l ↔ ∀ i, |x i| < l.toReal / 2 := by
  change (∀ i, ENNReal.ofReal (2 * |x i|) < l) ↔ _
  rw [← ENNReal.ofReal_toReal hl]
  simp only [ENNReal.toReal_ofReal hl'.le]
  constructor <;> intro H i
  · have := (ENNReal.ofReal_lt_ofReal_iff hl').mp (H i)
    linarith
  · exact ENNReal.ofReal_lt_ofReal_iff hl' |>.mpr (by linarith [H i])

/-- A coordinate differs from any fixed value almost everywhere. -/
theorem ae_coord_ne (i : Fin 2) (c : ℝ) :
    ∀ᵐ x : Plane ∂volume, x i ≠ c := by
  have hh : ∀ᵐ x : Fin 2 → ℝ ∂volume, x i ≠ c := by
    rw [volume_pi]
    exact Measure.ae_eval_ne _ _ _
  exact (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving.ae hh

/-- A bound on the two coordinates controls the planar norm. -/
theorem norm_le_side {L : ℝ} (hL : 0 < L) {x : Plane}
    (hx : ∀ i, |x i| ≤ L / 2) : ‖x‖ ≤ L := by
  apply nonneg_le_nonneg_of_sq_le_sq hL.le
  rw [← sq, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  nlinarith only [pow_le_pow_left₀ (abs_nonneg _) (hx 0) 2,
    pow_le_pow_left₀ (abs_nonneg _) (hx 1) 2, sq_nonneg L]

/-- The finite cell is contained in the closed ball of radius the period. -/
theorem cell_subset_ball {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    cell l ⊆ closedBall (0 : Plane) l.toReal := by
  intro x hx
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
  rw [mem_closedBall_zero_iff]
  refine norm_le_side hL fun i => ?_
  have := hx i
  rw [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_lt_ofReal_iff hL] at this
  linarith

/-- A point in the finite cell has norm at most the period. -/
theorem norm_le_of_mem_cell {l : ℝ≥0∞} (hl : 0 < l) (hlt : l ≠ ⊤) :
    ∀ x ∈ cell l, ‖x‖ ≤ l.toReal := by
  intro x hx
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    cell_subset_ball hl (lt_top_iff_ne_top.mpr hlt) hx

/-- Dilating a point is equivalent to shrinking the period in the membership test. -/
theorem smul_mem_cell_iff {l : ℝ≥0∞} (hlt : l < ⊤) {a : ℝ} (ha : 0 < a)
    (x : Plane) : a • x ∈ cell l ↔ x ∈ cell (l / ENNReal.ofReal a) := by
  have hlt' : l / ENNReal.ofReal a < ⊤ :=
    ENNReal.div_lt_top hlt.ne (ENNReal.ofReal_pos.mpr ha).ne'
  unfold cell
  apply forall_congr'
  intro i
  nth_rw 1 [← ENNReal.ofReal_toReal hlt.ne]
  rw [← ENNReal.ofReal_toReal hlt'.ne, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), lt_div_iff₀ ha]
  rw [show 2 * (a * |x i|) = 2 * |x i| * a by ring]

/-- The restriction of planar volume to a finite cell is finite. -/
theorem isFiniteMeasure_cell {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    IsFiniteMeasure ((volume : Measure Plane).restrict (cell l)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (cell_subset_ball hl hlt)).trans_lt measure_closedBall_lt_top⟩

end KPZ
