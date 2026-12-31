module

public import SigmaModel.Proofs.Bg.Paths.Fourier.Cells

/-! Subdivision and volume of the cell tests used by `FieldCutoffPaths` (L8280, L8293). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldPaths

open Bg Bg.DyadicNegativeSobolev Bg.PeriodicFourier

theorem cell_volume (a : Amb 2) {L : ℝ} (hL : 0 < L) {l : ℕ} (i : CellIndex l) :
    volume (dyadicCell a L l i) = ENNReal.ofReal (cellSide L l ^ 2) := by
  rw [cell_eq_square]
  let d := cellSide L l
  let b := cellCorner a L l i
  have hd := cellSide_pos hL l
  have hpos : 0 < d ^ 2 := by positivity
  have h := (squareMeasure_probability b d hd).measure_univ
  rw [fourierSquareMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at h
  change ENNReal.ofReal ((d ^ 2)⁻¹) * volume (fourierSquare b d) = 1 at h
  calc
    _ = ENNReal.ofReal (d ^ 2) * (ENNReal.ofReal ((d ^ 2)⁻¹) * volume (fourierSquare b d)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne',
        ENNReal.ofReal_one, one_mul]
    _ = _ := by rw [h, mul_one]

theorem mem_cell_iff {a x : Amb 2} {L : ℝ} {l : ℕ} {i : CellIndex l} :
    x ∈ dyadicCell a L l i ↔ ∀ j, a j + cellSide L l * (i j : ℕ) ≤ x j ∧
      x j < a j + cellSide L l * (i j : ℕ) + cellSide L l := by
  simp only [dyadicCell, Set.mem_ofPred_eq, cellSide]
  simp only [div_mul_eq_mul_div]
  have he (j : Fin 2) : L * ((i j : ℕ) + 1) / (2 : ℝ) ^ l =
      L * (i j : ℕ) / (2 : ℝ) ^ l + L / (2 : ℝ) ^ l := by ring
  simp only [he, add_assoc]

/-- Dividing each fine index by two gives the unique containing parent. -/
def cellParent {l : ℕ} (i : CellIndex (l + 1)) : CellIndex l :=
  fun j => ⟨(i j : ℕ) / 2, by
    have hi : (i j : ℕ) < 2 ^ l * 2 := by simpa only [pow_succ] using (i j).isLt
    omega⟩

theorem cell_subset_parent (a : Amb 2) {L : ℝ} (hL : 0 < L) {l : ℕ}
    (i : CellIndex (l + 1)) : dyadicCell a L (l + 1) i ⊆ dyadicCell a L l (cellParent i) := by
  intro x hx
  rw [mem_cell_iff] at hx ⊢
  intro j
  have hl : cellSide L l = 2 * cellSide L (l + 1) := by
    dsimp [cellSide]
    rw [pow_succ]
    field_simp
  have hi₁ : 2 * ((cellParent i j : ℕ) : ℝ) ≤ (i j : ℕ) := by
    exact_mod_cast (show 2 * ((i j : ℕ) / 2) ≤ (i j : ℕ) by omega)
  have hi₂ : ((i j : ℕ) : ℝ) + 1 ≤ 2 * ((cellParent i j : ℕ) + 1) := by
    exact_mod_cast (show (i j : ℕ) + 1 ≤ 2 * ((i j : ℕ) / 2 + 1) by omega)
  have hd := (cellSide_pos hL (l + 1)).le
  have h₁ := mul_le_mul_of_nonneg_left hi₁ hd
  have h₂ := mul_le_mul_of_nonneg_left hi₂ hd
  have h := hx j
  change a j + cellSide L (l + 1) * (i j : ℕ) ≤ x j ∧
    x j < a j + cellSide L (l + 1) * (i j : ℕ) + cellSide L (l + 1) at h
  change a j + cellSide L l * (cellParent i j : ℕ) ≤ x j ∧
    x j < a j + cellSide L l * (cellParent i j : ℕ) + cellSide L l
  rw [hl]
  constructor <;> linarith only [h.1, h.2, h₁, h₂]

theorem cell_partition_parent (a : Amb 2) {L : ℝ} (hL : 0 < L) {l : ℕ} (i : CellIndex l) :
    (⋃ j ∈ (Finset.univ.filter (fun j : CellIndex (l + 1) => cellParent j = i)),
      dyadicCell a L (l + 1) j) = dyadicCell a L l i := by
  classical
  ext x
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl, hx⟩
    exact cell_subset_parent a hL j hx
  · intro hx
    have h := cell_subset hL i hx
    rw [← cell_iUnion a L hL (l + 1)] at h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    refine ⟨j, ?_, hj⟩
    by_contra hne
    exact Set.disjoint_left.mp (cell_disjoint a L hL l hne)
      (cell_subset_parent a hL j hj) hx

end SigmaModel.FieldPaths
