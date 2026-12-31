module

public import SigmaModel.Statements.Compact.Kernels
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! Cut-grid weights and block diameters for the coercivity at P2:L1049.
-/

public section

open SigmaModel.Compact
open scoped Matrix

namespace SigmaModel.CompactCovarianceAux

private theorem axis_interval {L r x : ℕ} (hL : 0 < L) :
    axisStart L r (axisIndex L r x) ≤ x ∧ x < axisStart L r (axisIndex L r x + 1) := by
  unfold axisIndex
  split_ifs with h
  · have hy : x / (L + 1) < r :=
      (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [Nat.mul_comm] using h)
    have h1 := Nat.div_mul_le_self x (L + 1)
    have h2 := Nat.lt_mul_div_succ x (show 0 < L + 1 by omega)
    simp only [axisStart, min_eq_left hy.le, min_eq_left (Nat.succ_le_of_lt hy)]
    constructor <;> nlinarith
  · have hrx : r ≤ x := by
      apply le_trans _ (Nat.le_of_not_gt h)
      nlinarith
    have hy : r ≤ (x - r) / L := by
      apply (Nat.le_div_iff_mul_le hL).2
      have htr : x - r + r = x := Nat.sub_add_cancel hrx
      nlinarith [Nat.le_of_not_gt h]
    have h1 := Nat.div_mul_le_self (x - r) L
    have h2 := Nat.lt_mul_div_succ (x - r) hL
    have htr : x - r + r = x := Nat.sub_add_cancel hrx
    simp only [axisStart, min_eq_right hy, min_eq_right (hy.trans (Nat.le_succ _))]
    constructor <;> nlinarith

private theorem axis_strict {L r : ℕ} (hL : 0 < L) : StrictMono (axisStart L r) := by
  apply strictMono_nat_of_lt_succ
  intro y
  unfold axisStart
  rw [Nat.mul_succ]
  have hm : min y r ≤ min (y + 1) r := min_le_min_right r (Nat.le_succ y)
  omega

private theorem axis_end {g : Grid} (hg : g.Legal) :
    axisStart g.L g.remainder g.coarse = g.fine := by
  unfold axisStart
  rw [min_eq_right hg.2.2.2.2]
  unfold Grid.remainder
  have := hg.2.2.1
  omega

private theorem axis_lt {g : Grid} (hg : g.Legal) {x : ℕ} (hx : x < g.fine) :
    axisIndex g.L g.remainder x < g.coarse := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hh := (axis_interval (L := g.L) (r := g.remainder) (x := x) hL).1
  by_contra! hc
  have h := (axis_strict (r := g.remainder) hL).monotone hc
  rw [axis_end hg] at h
  omega

private theorem axis_width (g : Grid) (y : ℕ) :
    axisStart g.L g.remainder (y + 1) = axisStart g.L g.remainder y + g.width y := by
  unfold axisStart Grid.width
  rw [Nat.mul_succ]
  split_ifs with h
  · rw [min_eq_left (by omega : y ≤ g.remainder),
      min_eq_left (by omega : y + 1 ≤ g.remainder)]
    omega
  · rw [min_eq_right (by omega : g.remainder ≤ y),
      min_eq_right (by omega : g.remainder ≤ y + 1)]
    omega

private theorem index_bounds (g : Grid) (hg : g.Legal) (x : g.X) :
    (axisStart g.L g.remainder (g.index x).1.val ≤ x.1.val ∧
      x.1.val < axisStart g.L g.remainder (g.index x).1.val + g.width (g.index x).1.val) ∧
    (axisStart g.L g.remainder (g.index x).2.val ≤ x.2.val ∧
      x.2.val < axisStart g.L g.remainder (g.index x).2.val + g.width (g.index x).2.val) := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  constructor
  · simp only [Grid.index, ZMod.val_natCast_of_lt (axis_lt hg x.1.val_lt)]
    rw [← axis_width]
    exact axis_interval hL
  · simp only [Grid.index, ZMod.val_natCast_of_lt (axis_lt hg x.2.val_lt)]
    rw [← axis_width]
    exact axis_interval hL

private theorem axis_center (g : Grid) (hg : g.Legal) (hL₁ : 10 ≤ g.L) (y : ZMod g.coarse) :
    let k := axisStart g.L g.remainder y.val + g.width y.val / 2
    k < g.fine ∧ axisIndex g.L g.remainder k = y.val ∧
      |g.coord y.val k| ≤ 1 / 10 := by
  dsimp only
  let k := axisStart g.L g.remainder y.val + g.width y.val / 2
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hwidth : g.L ≤ g.width y.val := by unfold Grid.width; omega
  have hw : 10 ≤ g.width y.val := hL₁.trans hwidth
  have hlo : axisStart g.L g.remainder y.val ≤ k := by dsimp [k]; omega
  have hhi : k < axisStart g.L g.remainder (y.val + 1) := by
    rw [axis_width]
    dsimp [k]
    omega
  have hfin : k < g.fine := hhi.trans_le
    ((axis_strict (r := g.remainder) hL).monotone (show y.val + 1 ≤ g.coarse by
      have := y.val_lt
      omega) |>.trans_eq (axis_end hg))
  have hi := axis_interval (L := g.L) (r := g.remainder) (x := k) hL
  have he : axisIndex g.L g.remainder k = y.val := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have h' := (axis_strict (r := g.remainder) hL).monotone
        (show axisIndex g.L g.remainder k + 1 ≤ y.val by omega)
      omega
    · have h' := (axis_strict (r := g.remainder) hL).monotone
        (show y.val + 1 ≤ axisIndex g.L g.remainder k by omega)
      omega
  refine ⟨hfin, he, ?_⟩
  change |g.coord y.val k| ≤ _
  unfold Grid.coord
  dsimp only [k]
  push_cast
  rw [add_sub_cancel_left, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (g.width y.val) : 0 ≤ (g.width y.val : ℝ))]
  have hw' : (10 : ℝ) ≤ g.width y.val := by exact_mod_cast hw
  have h1 : (2 : ℝ) * (g.width y.val / 2 : ℕ) ≤ g.width y.val := by
    exact_mod_cast (Nat.mul_div_le (g.width y.val) 2)
  have h2 : (g.width y.val : ℝ) ≤ 2 * (g.width y.val / 2 : ℕ) + 1 := by
    exact_mod_cast (show g.width y.val ≤ 2 * (g.width y.val / 2) + 1 by omega)
  rw [div_le_iff₀ (by positivity : 0 < (g.width y.val : ℝ)), abs_le]
  constructor <;> linarith

private theorem raw_nonneg (g : Grid) {φ : ℝ → ℝ} (hφ : IsBump φ) (Y : g.Y) (x : g.X) :
    0 ≤ g.raw φ Y x := by
  unfold Grid.raw
  split <;> simp [mul_nonneg, hφ.nonneg]

private theorem raw_positive (g : Grid) (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (Y : g.Y) : 0 < ∑ x, g.raw φ Y x := by
  let a := axisStart g.L g.remainder Y.1.val + g.width Y.1.val / 2
  let b := axisStart g.L g.remainder Y.2.val + g.width Y.2.val / 2
  -- The middle offset is within half a lattice spacing of the bump centre.
  have ha := axis_center g hg hL Y.1
  have hb := axis_center g hg hL Y.2
  let x : g.X := (a, b)
  have hx1 : x.1.val = a := ZMod.val_natCast_of_lt ha.1
  have hx2 : x.2.val = b := ZMod.val_natCast_of_lt hb.1
  have hx : g.index x = Y := by
    unfold Grid.index
    rw [hx1, hx2, ha.2.1, hb.2.1]
    simp
  apply Finset.sum_pos' (fun z _ => raw_nonneg g hφ Y z)
  refine ⟨x, Finset.mem_univ _, ?_⟩
  rw [Grid.raw, ite_eq_left hx, hx1, hx2]
  exact mul_pos (hφ.pos _ (by convert ha.2.2 using 1; norm_num))
    (hφ.pos _ (by convert hb.2.2 using 1; norm_num))

theorem weights (g : Grid) (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) :
    (∀ Y x, 0 ≤ g.Q φ Y x) ∧ (∀ Y, ∑ x, g.Q φ Y x = 1) ∧
      (∀ Y x, g.index x ≠ Y → g.Q φ Y x = 0) := by
  refine ⟨fun Y x => div_nonneg (raw_nonneg g hφ Y x) (raw_positive g hg hL hφ Y).le, ?_, ?_⟩
  · intro Y
    unfold Grid.Q
    rw [← Finset.sum_div, div_self (raw_positive g hg hL hφ Y).ne']
  · intro Y x h
    simp [Grid.Q, Grid.raw, h]

/-- Sites with the same cut-grid label have graph distance at most twice the side bound. -/
theorem blockDiameter (g : Grid) (hg : g.Legal) {x y : g.X}
    (h : g.index x = g.index y) : siteDist x y ≤ 2 * (g.L + 1) := by
  have hx := index_bounds g hg x
  have hy := index_bounds g hg y
  rw [h] at hx
  have hw (k : ℕ) : g.width k ≤ g.L + 1 := by unfold Grid.width; split <;> omega
  have hd (a b : ZMod g.fine) (h : ((a.val : ℤ) - (b.val : ℤ)).natAbs ≤ g.L + 1) :
      (a - b).valMinAbs.natAbs ≤ g.L + 1 := by
    apply le_trans _ h
    apply ZMod.natAbs_min_of_le_div_two
    · rw [ZMod.coe_valMinAbs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · exact ZMod.natAbs_valMinAbs_le _
  have h1 : ((x.1.val : ℤ) - (y.1.val : ℤ)).natAbs ≤ g.L + 1 := by
    have := hw (g.index y).1.val
    omega
  have h2 : ((x.2.val : ℤ) - (y.2.val : ℤ)).natAbs ≤ g.L + 1 := by
    have := hw (g.index y).2.val
    omega
  unfold siteDist
  have := hd x.1 y.1 h1
  have := hd x.2 y.2 h2
  omega

end SigmaModel.CompactCovarianceAux
