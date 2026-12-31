module

public import SigmaModel.Proofs.Compact.MinimumMatch.LiftedMatch

/-!
# The signed fine correspondence preserves the graph distance, P2:L973–978.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

private def axisModDist (R : ℕ) (d : ℤ) : ℕ := ((d : ZMod R).valMinAbs).natAbs

private theorem axisModDist_neg (R : ℕ) (d : ℤ) :
    axisModDist R (-d) = axisModDist R d := by
  simp [axisModDist, ZMod.natAbs_valMinAbs_neg]

private theorem siteDist_axisSum {R : ℕ} [NeZero R] (a b : Site R R) :
    siteDist a b = ∑ j : Fin 2, axisModDist R ((axisVal a j : ℤ) - axisVal b j) := by
  simp [Fin.sum_univ_two, axisModDist, axisVal, siteDist]

private theorem axisModDist_small {R : ℕ} [NeZero R] {d : ℤ}
    (h : 2 * d.natAbs < R) : axisModDist R d = d.natAbs := by
  unfold axisModDist
  have he : (d : ZMod R).valMinAbs = d :=
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by
      change -(R : ℤ) < d * 2 ∧ d * 2 ≤ R
      omega⟩
  rw [he]

/-- The regular part of an interval has the common linear start formula. -/
private theorem regular_fine_axis (g : Grid) (hg : g.Legal) (x : g.X) (j : Fin 2)
    (hreg : g.remainder ≤ axisVal (g.index x) j) :
    ∃ d : ℕ, d < g.L ∧ axisVal x j = g.L * axisVal (g.index x) j + g.remainder + d := by
  have hp := partition_index g hg x j
  have hb := offset_bound g hg x
  fin_cases j
  · change g.remainder ≤ (g.index x).1.val at hreg
    change axisStart g.L g.remainder (g.index x).1.val ≤ x.1.val ∧
      x.1.val < axisStart g.L g.remainder ((g.index x).1.val + 1) at hp
    have hform : axisStart g.L g.remainder (g.index x).1.val =
        g.L * (g.index x).1.val + g.remainder := by
      simp [axisStart, min_eq_right hreg]
    rw [hform] at hp
    refine ⟨(offset g x).1, ?_, ?_⟩
    · simpa [Grid.width, not_lt_of_ge hreg] using hb.1
    · change x.1.val = g.L * (g.index x).1.val + g.remainder + (offset g x).1
      rw [offset, hform]
      omega
  · change g.remainder ≤ (g.index x).2.val at hreg
    change axisStart g.L g.remainder (g.index x).2.val ≤ x.2.val ∧
      x.2.val < axisStart g.L g.remainder ((g.index x).2.val + 1) at hp
    have hform : axisStart g.L g.remainder (g.index x).2.val =
        g.L * (g.index x).2.val + g.remainder := by
      simp [axisStart, min_eq_right hreg]
    rw [hform] at hp
    refine ⟨(offset g x).2, ?_, ?_⟩
    · simpa [Grid.width, not_lt_of_ge hreg] using hb.2
    · change x.2.val = g.L * (g.index x).2.val + g.remainder + (offset g x).2
      rw [offset, hform]
      omega

/-- In a transformed axis, the representative displacement of two sites
in the patch is at most twice its radius in blocks, times the block side,
plus one block for their offsets. -/
theorem fine_axis_difference {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hsame : m.sameGrid = false → g'.remainder = 0)
    (x y : FinePatch g o r) (j : Fin 2)
    (htrans : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0) :
    ((axisVal x.val j : ℤ) - axisVal y.val j).natAbs ≤ g.L * (2 * r + 1) := by
  let X := inclNeighbourhood (by omega : r ≤ s) ⟨g.index x.val, x.property⟩
  let Y := inclNeighbourhood (by omega : r ≤ s) ⟨g.index y.val, y.property⟩
  have hX : siteDist o X ≤ r := by
    rw [Bg.PathGeometry.dist_comm]
    exact (mem_single_neighbourhood _ _ _).1 x.property
  have hY : siteDist o Y ≤ r := by
    rw [Bg.PathGeometry.dist_comm]
    exact (mem_single_neighbourhood _ _ _).1 y.property
  obtain ⟨hregx, _⟩ := matched_regular_axis hg hg' hr m hl hsame X hX j htrans
  obtain ⟨hregy, _⟩ := matched_regular_axis hg hg' hr m hl hsame Y hY j htrans
  obtain ⟨a, ha, hax⟩ := regular_fine_axis g hg x.val j hregx
  obtain ⟨b, hb, hby⟩ := regular_fine_axis g hg y.val j hregy
  have hm := m.margin o (Finset.mem_singleton_self _) j htrans
  have hm' : s + 1 ≤ axisVal o j ∧ axisVal o j + s + 2 ≤ g.coarse := by
    fin_cases j <;> simpa [axisVal] using hm
  have hxcl := coord_close o X j r hX (by omega) (by omega)
  have hycl := coord_close o Y j r hY (by omega) (by omega)
  change (axisVal (g.index x.val) j : ℤ) - axisVal o j ∈ Set.Icc (-(r : ℤ)) r at hxcl
  change (axisVal (g.index y.val) j : ℤ) - axisVal o j ∈ Set.Icc (-(r : ℤ)) r at hycl
  obtain ⟨hxlo, hxhi⟩ := hxcl
  obtain ⟨hylo, hyhi⟩ := hycl
  have he : (axisVal x.val j : ℤ) - axisVal y.val j =
      (g.L : ℤ) * ((axisVal (g.index x.val) j : ℤ) - axisVal (g.index y.val) j) + a - b := by
    rw [hax, hby]
    push_cast
    ring
  rw [he]
  have ha' : (a : ℤ) < g.L := by exact_mod_cast ha
  have hb' : (b : ℤ) < g.L := by exact_mod_cast hb
  have hL : (0 : ℤ) ≤ g.L := by positivity
  have hcl : (-(2 : ℤ) * r) ≤
      (axisVal (g.index x.val) j : ℤ) - axisVal (g.index y.val) j ∧
      (axisVal (g.index x.val) j : ℤ) - axisVal (g.index y.val) j ≤ 2 * r := by omega
  have hlo := mul_le_mul_of_nonneg_left hcl.1 hL
  have hhi := mul_le_mul_of_nonneg_left hcl.2 hL
  have hN : ((g.L * (2 * r + 1) : ℕ) : ℤ) = (g.L : ℤ) * (2 * (r : ℤ) + 1) := by
    push_cast
    rfl
  have hl' : -(2 * ((g.L : ℤ) * r)) ≤
      (g.L : ℤ) * ((axisVal (g.index x.val) j : ℤ) - axisVal (g.index y.val) j) := by
    calc
      _ = (g.L : ℤ) * (-2 * r) := by ring
      _ ≤ _ := hlo
  have hh' : (g.L : ℤ) * ((axisVal (g.index x.val) j : ℤ) - axisVal (g.index y.val) j) ≤
      2 * ((g.L : ℤ) * r) := by
    calc
      _ ≤ (g.L : ℤ) * (2 * r) := hhi
      _ = _ := by ring
  have hn' : ((g.L * (2 * r + 1) : ℕ) : ℤ) = 2 * ((g.L : ℤ) * r) + g.L := by
    rw [hN]
    ring
  omega

/-- Distances between any two fine sites in the matched patch are preserved.
The size bound keeps the finer representative lifts below half the period. -/
theorem finePatchEquiv_dist {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hf' : m.sameGrid = false → g.fine ≤ g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0)
    (hsize : 2 * (g.L * (2 * r + 1)) < g.fine)
    (x y : FinePatch g o r) :
    siteDist (finePatchEquiv hg hg' hr m hl hf hsame x).val
      (finePatchEquiv hg hg' hr m hl hf hsame y).val = siteDist x.val y.val := by
  let x' := (finePatchEquiv hg hg' hr m hl hf hsame x).val
  let y' := (finePatchEquiv hg hg' hr m hl hf hsame y).val
  rw [siteDist_axisSum, siteDist_axisSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx := finePatchEquiv_coordinate hg hg' hr m hl hf hsame x j
  have hy := finePatchEquiv_coordinate hg hg' hr m hl hf hsame y j
  dsimp only at hx hy
  cases hsg : m.sameGrid
  · have hx' := hx.2 hsg
    have hy' := hy.2 hsg
    have he : (((axisVal x' j : ℤ) - axisVal y' j : ℤ) : ZMod g'.fine) =
        (((axisVal x.val j : ℤ) - axisVal y.val j : ℤ) : ZMod g'.fine) := by
      rw [Int.cast_sub, hx', hy']
      push_cast
      ring
    have hsmall := fine_axis_difference hg hg' hr m hl hsame x y j (Or.inl hsg)
    have hsmall' : 2 * ((axisVal x.val j : ℤ) - axisVal y.val j).natAbs < g'.fine :=
      (Nat.mul_le_mul_left 2 hsmall).trans_lt (hsize.trans_le (hf' hsg))
    rw [axisModDist, he]
    change axisModDist g'.fine _ = axisModDist g.fine _
    rw [axisModDist_small hsmall',
      axisModDist_small ((Nat.mul_le_mul_left 2 hsmall).trans_lt hsize)]
  · change axisModDist g'.fine ((axisVal x' j : ℤ) - axisVal y' j) =
      axisModDist g.fine ((axisVal x.val j : ℤ) - axisVal y.val j)
    have he : axisModDist g'.fine ((axisVal x' j : ℤ) - axisVal y' j) =
        axisModDist g.fine ((axisVal x' j : ℤ) - axisVal y' j) :=
      congrArg (fun R => axisModDist R ((axisVal x' j : ℤ) - axisVal y' j)) (hf hsg).symm
    rw [he]
    rcases m.sign_ok j with hsign | hsign
    · have hx' := (hx.1 hsg).1 hsign
      have hy' := (hy.1 hsg).1 hsign
      change axisModDist g.fine ((axisVal x' j : ℤ) - axisVal y' j) = _
      rw [hx', hy']
      congr 1
      ring
    · have hx' := (hx.1 hsg).2 hsign
      have hy' := (hy.1 hsg).2 hsign
      change axisModDist g.fine ((axisVal x' j : ℤ) - axisVal y' j) = _
      rw [hx', hy', show
        (g.L : ℤ) * (m.shift j + 1) + 2 * (g.remainder : ℤ) - 1 - axisVal x.val j -
          ((g.L : ℤ) * (m.shift j + 1) + 2 * (g.remainder : ℤ) - 1 - axisVal y.val j) =
          -((axisVal x.val j : ℤ) - axisVal y.val j) by ring, axisModDist_neg]

end SigmaModel.CompactMinimumComparison

