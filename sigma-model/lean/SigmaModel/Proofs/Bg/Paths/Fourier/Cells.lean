module

public import SigmaModel.Proofs.Bg.Paths.Fourier.Square
public import Mathlib.MeasureTheory.Integral.Prod

/-! # DyadicNegativeSobolev
The dyadic partition and a cellwise mean subtraction estimate for L8289–L8293. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.Bg.DyadicNegativeSobolev

open PeriodicFourier

abbrev CellIndex (l : ℕ) := Fin 2 → Fin (2 ^ l)

@[expose] noncomputable def cellSide (L : ℝ) (l : ℕ) : ℝ := L / (2 : ℝ) ^ l

noncomputable def cellCorner (a : Amb 2) (L : ℝ) (l : ℕ) (i : CellIndex l) : Amb 2 :=
  WithLp.toLp 2 (fun j => a j + cellSide L l * (i j : ℕ))

theorem cellSide_pos {L : ℝ} (hL : 0 < L) (l : ℕ) : 0 < cellSide L l := by
  unfold cellSide
  positivity

theorem cell_eq_square (a : Amb 2) (L : ℝ) (l : ℕ) (i : CellIndex l) :
    dyadicCell a L l i = fourierSquare (cellCorner a L l i) (cellSide L l) := by
  rw [square_eq_box]
  ext x
  change (∀ j, _ ≤ x j ∧ x j < _) ↔ ∀ j, x j ∈ Ico _ _
  simp only [mem_Ico, cellCorner, WithLp.ofLp_toLp, cellSide, div_mul_eq_mul_div]
  constructor <;> intro h j <;> specialize h j <;>
    exact ⟨by simpa [dyadicCell] using h.1, by convert h.2 using 1; ring⟩

theorem cell_measurable (a : Amb 2) (L : ℝ) (l : ℕ) (i : CellIndex l) :
    MeasurableSet (dyadicCell a L l i) := by
  rw [cell_eq_square, square_eq_box]
  have he : {x : Amb 2 | ∀ j, x j ∈ Ico (cellCorner a L l i j)
      (cellCorner a L l i j + cellSide L l)} =
      ⋂ j : Fin 2, (fun x : Amb 2 => x j) ⁻¹'
        Ico (cellCorner a L l i j) (cellCorner a L l i j + cellSide L l) := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_Ico.preimage
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable)

private theorem cell_floor {a : Amb 2} {L : ℝ} (hL : 0 < L) {l : ℕ}
    {i : CellIndex l} {x : Amb 2} (hx : x ∈ dyadicCell a L l i) (j : Fin 2) :
    ⌊(x j - a j) / cellSide L l⌋ = (i j : ℕ) := by
  have hd := cellSide_pos hL l
  rw [cell_eq_square, square_eq_box] at hx
  have hb := hx j
  change a j + cellSide L l * (i j : ℕ) ≤ x j ∧
    x j < a j + cellSide L l * (i j : ℕ) + cellSide L l at hb
  rw [Int.floor_eq_iff]
  push_cast
  exact ⟨(le_div_iff₀ hd).2 (by linarith [hb.1]),
    (div_lt_iff₀ hd).2 (by linarith [hb.2])⟩

theorem cell_disjoint (a : Amb 2) (L : ℝ) (hL : 0 < L) (l : ℕ) :
    Pairwise fun i j => Disjoint (dyadicCell a L l i) (dyadicCell a L l j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  apply hij
  funext k
  apply Fin.ext
  exact_mod_cast (cell_floor hL hi k).symm.trans (cell_floor hL hj k)

theorem cell_subset {a : Amb 2} {L : ℝ} (hL : 0 < L) {l : ℕ} (i : CellIndex l) :
    dyadicCell a L l i ⊆ fourierSquare a L := by
  rw [cell_eq_square, square_eq_box, square_eq_box]
  intro x hx j
  have hj := hx j
  have hd := cellSide_pos hL l
  have hi : ((i j : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ l := by
    exact_mod_cast (Nat.succ_le_of_lt (i j).isLt)
  have he : cellSide L l * (2 : ℝ) ^ l = L :=
    div_mul_cancel₀ _ (by positivity)
  change a j + cellSide L l * (i j : ℕ) ≤ x j ∧
    x j < a j + cellSide L l * (i j : ℕ) + cellSide L l at hj
  have hb := mul_le_mul_of_nonneg_left hi hd.le
  exact ⟨by linarith [hj.1, mul_nonneg hd.le (Nat.cast_nonneg (i j : ℕ))],
    by linarith [hj.2]⟩

theorem cell_iUnion (a : Amb 2) (L : ℝ) (hL : 0 < L) (l : ℕ) :
    (⋃ i : CellIndex l, dyadicCell a L l i) = fourierSquare a L := by
  refine subset_antisymm (iUnion_subset fun i => cell_subset hL i) ?_
  intro x hx
  rw [square_eq_box] at hx
  let d := cellSide L l
  have hd : 0 < d := cellSide_pos hL l
  have he : d * (2 : ℝ) ^ l = L := div_mul_cancel₀ _ (by positivity)
  let r (j : Fin 2) := (x j - a j) / d
  have hr (j : Fin 2) : 0 ≤ r j ∧ r j < (2 : ℝ) ^ l := by
    exact ⟨div_nonneg (sub_nonneg.mpr (hx j).1) hd.le,
      (div_lt_iff₀ hd).2 (by linarith [(hx j).2])⟩
  have hn (j : Fin 2) : 0 ≤ ⌊r j⌋ := Int.floor_nonneg.mpr (hr j).1
  have hnat (j : Fin 2) : (⌊r j⌋.toNat : ℤ) = ⌊r j⌋ := Int.toNat_of_nonneg (hn j)
  have hnlt (j : Fin 2) : ⌊r j⌋.toNat < 2 ^ l := by
    have hz : ⌊r j⌋ < ((2 ^ l : ℕ) : ℤ) := Int.floor_lt.mpr (by simpa using (hr j).2)
    rw [← hnat j] at hz
    exact_mod_cast hz
  let i (j : Fin 2) : Fin (2 ^ l) := ⟨⌊r j⌋.toNat, hnlt j⟩
  apply mem_iUnion.mpr ⟨i, ?_⟩
  rw [cell_eq_square, square_eq_box]
  intro j
  have hcast : ((i j : ℕ) : ℝ) = (⌊r j⌋ : ℝ) := by
    exact_mod_cast hnat j
  change a j + d * (i j : ℕ) ≤ x j ∧ x j < a j + d * (i j : ℕ) + d
  rw [hcast]
  have hlow := (le_div_iff₀ hd).1 (Int.floor_le (r j))
  have hhigh := (div_lt_iff₀ hd).1 (Int.lt_floor_add_one (r j))
  exact ⟨by linarith, by linarith⟩

end SigmaModel.Bg.DyadicNegativeSobolev
