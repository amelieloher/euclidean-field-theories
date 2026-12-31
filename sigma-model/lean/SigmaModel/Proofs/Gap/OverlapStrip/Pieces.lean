module

public import SigmaModel.Statements.Gap.OverlapTrial
import Mathlib.Order.Interval.Finset.Nat

/-! # Ordered transverse intervals of the tapered strip (P2:L6074–6081). -/

public section

namespace SigmaModel.GapOverlapStrip

/-- Ordered pieces and their coverage of the transverse side. -/
structure Pieces (h : ℕ) where
  count : ℕ
  row : ℕ → ℕ
  length : ℕ → ℕ
  halfWidth : ℕ → ℕ
  radius : ℕ → ℕ
  fits : ∀ i < count, 1 ≤ length i ∧ row i+length i ≤ h
  covers : ∀ y < h, ∃! i, i < count ∧ row i ≤ y ∧ y < row i+length i

namespace Pieces

variable {h : ℕ} (p : Pieces h)

@[expose] def rows (i : ℕ) : Finset ℕ := Finset.Ico (p.row i) (p.row i+p.length i)

theorem row_unique {i j y : ℕ} (hi : i < p.count) (hj : j < p.count)
    (hy : y ∈ p.rows i) (hy' : y ∈ p.rows j) : i = j := by
  have hY := (Finset.mem_Ico.mp hy).2.trans_le (p.fits i hi).2
  obtain ⟨k, _, hk⟩ := p.covers y hY
  exact (hk i ⟨hi, Finset.mem_Ico.mp hy⟩).trans (hk j ⟨hj, Finset.mem_Ico.mp hy'⟩).symm

/-- The width at a row is the width of its unique piece. -/
noncomputable def widthAt (y : ℕ) : ℕ :=
  if hy : y < h then p.halfWidth (p.covers y hy).exists.choose else 0

theorem widthAt_eq {i y : ℕ} (hi : i < p.count) (hy : y ∈ p.rows i) :
    p.widthAt y = p.halfWidth i := by
  have hY := (Finset.mem_Ico.mp hy).2.trans_le (p.fits i hi).2
  rw [widthAt, dite_eq_left hY]
  have hk := (p.covers y hY).exists.choose_spec
  rw [p.row_unique hk.1 hi (Finset.mem_Ico.mpr hk.2) hy]

theorem sum_widthAt (f : ℕ → ℝ) :
    (∑ y ∈ Finset.range h, f (p.widthAt y)) =
      ∑ i ∈ Finset.range p.count, (p.length i : ℝ) * f (p.halfWidth i) := by
  have hU : (Finset.range p.count).biUnion p.rows = Finset.range h := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_range, rows, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, _, hy⟩
      exact hy.trans_le (p.fits i hi).2
    · intro hy
      obtain ⟨i, hi, hy⟩ := (p.covers y hy).exists
      exact ⟨i, hi, hy⟩
  rw [← hU, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_congr rfl (fun y hy => congrArg f (p.widthAt_eq (Finset.mem_range.mp hi) hy)),
      Finset.sum_const, nsmul_eq_mul, rows, Nat.card_Ico, Nat.add_sub_cancel_left]
  · intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun _ hy hy' =>
      hij (p.row_unique (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hy hy')

end Pieces

end SigmaModel.GapOverlapStrip
