module

public import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
public import Mathlib.Data.Pi.Interval

/-! Grid mass estimates for the support and parent weights of `FieldRefinedWeights`,
L8120–L8125. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.RefinedWeights

/-- Only finitely many cells of a positive mesh meet a bounded ball. -/
theorem gridCells_meeting_ball_finite (a : Amb 2) {h : ℝ} (hh : 0 < h) (R : ℝ) :
    {z : Bg.Lattice | ∃ x ∈ Bg.gridCell a h z, ‖x‖ ≤ R}.Finite := by
  let S : Set ℤ := Icc ⌊(-R - ‖a‖) / h⌋ ⌊(R + ‖a‖) / h⌋
  refine (Set.Finite.pi (t := fun _ : Fin 2 => S)
    (fun _ => finite_Icc _ _)).subset ?_
  rintro z ⟨x, hx, hR⟩ i -
  have hcoord (v : Amb 2) : |v i| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hx' := abs_le.mp ((hcoord x).trans hR)
  have ha' := abs_le.mp (hcoord a)
  rw [← (Bg.Cell.mem_gridCell_iff a x hh z).mp hx i]
  exact ⟨Int.floor_mono ((div_le_div_iff_of_pos_right hh).2 (by linarith)),
    Int.floor_mono ((div_le_div_iff_of_pos_right hh).2 (by linarith))⟩

/-- The absolute masses of a finite family of disjoint grid cells cost at most the
`L¹` norm of the test. -/
theorem cellMass_finset_abs_le {f : Amb 2 → ℝ} (hf : Integrable f)
    (a : Amb 2) {h : ℝ} (hh : 0 < h) (S : Finset Bg.Lattice) :
    (∑ z ∈ S, |Bg.cellMass f a h z|) ≤ ∫ x, |f x| := by
  have hs := Bg.Cell.hasSum_gridIntegral a hh hf.abs
  calc
    _ ≤ ∑ z ∈ S, Bg.cellMass (fun x => |f x|) a h z := by
      apply Finset.sum_le_sum
      intro z _
      simpa only [Bg.cellMass, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Bg.gridCell a h z)) f
    _ ≤ _ := by
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum S fun z _ => integral_nonneg fun x => abs_nonneg (f x)

end SigmaModel.RefinedWeights
