module

public import SigmaModel.Defs.Compact.Allocation
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Tactic.FinCases

/-! Cut-grid interval and adjacency facts, P2:L887–889, L1122, L1471–1475.
-/

public section

namespace SigmaModel.CompactTransfer
open Compact Bg.PathGeometry

theorem axis_le {L r x : ℕ} (hL : 0 < L) :
    axisStart L r (axisIndex L r x) ≤ x ∧ x < axisStart L r (axisIndex L r x + 1) := by
  unfold axisStart axisIndex
  split_ifs with h
  · have hlt : x / (L + 1) < r := Nat.div_lt_of_lt_mul h
    have h1 := Nat.div_add_mod x (L + 1)
    have h2 := Nat.mod_lt x (Nat.succ_pos L)
    rw [min_eq_left hlt.le, min_eq_left (by omega)]
    generalize x / (L + 1) = k at *
    have e1 : (L + 1) * k = L * k + k := by ring
    have e2 : L * (k + 1) = L * k + L := by ring
    rw [e1] at h1
    have h2' : x % (L + 1) < L + 1 := h2
    omega
  · push Not at h
    have hrx : r ≤ x := by nlinarith
    have hr : r ≤ (x - r) / L := (Nat.le_div_iff_mul_le hL).mpr (by
      have : (L + 1) * r = L * r + r := by ring
      have h3 : r * L = L * r := mul_comm _ _
      omega)
    have h1 := Nat.div_add_mod (x - r) L
    have h2 := Nat.mod_lt (x - r) hL
    rw [min_eq_right hr, min_eq_right (by omega)]
    have e : L * ((x - r) / L + 1) = L * ((x - r) / L) + L := by ring
    omega

theorem axis_lt {g : Grid} (hg : g.Legal) {x : ℕ} (hx : x < g.fine) :
    axisIndex g.L g.remainder x < g.coarse := by
  obtain ⟨_, hL, hle, _, hr⟩ := hg
  have h := (axis_le (L := g.L) (r := g.remainder) (x := x) (by omega)).1
  by_contra hc
  push Not at hc
  have : axisStart g.L g.remainder g.coarse ≤
      axisStart g.L g.remainder (axisIndex g.L g.remainder x) := by
    unfold axisStart
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) (min_le_min_right _ hc)
  have e : axisStart g.L g.remainder g.coarse = g.fine := by
    unfold axisStart
    rw [min_eq_right hr]
    unfold Grid.remainder
    omega
  omega

theorem partition_index (g : Grid) (hg : g.Legal) (x : g.X) (j : Fin 2) :
    let a := if j = 0 then x.1.val else x.2.val
    let Y := if j = 0 then (g.index x).1.val else (g.index x).2.val
    axisStart g.L g.remainder Y ≤ a ∧ a < axisStart g.L g.remainder (Y + 1) := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  fin_cases j
  · simp only [Grid.index, Fin.zero_eta, ite_true]
    rw [ZMod.val_natCast_of_lt (axis_lt hg (ZMod.val_lt x.1))]
    exact axis_le hL
  · simp only [Grid.index, Fin.mk_one, one_ne_zero, ite_false]
    rw [ZMod.val_natCast_of_lt (axis_lt hg (ZMod.val_lt x.2))]
    exact axis_le hL

theorem start_strict {L r : ℕ} (hL : 0 < L) : StrictMono (axisStart L r) := by
  intro a b hab
  unfold axisStart
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hab hL)
    (min_le_min_right _ hab.le)

theorem start_succ (g : Grid) (y : ℕ) :
    axisStart g.L g.remainder (y + 1) = axisStart g.L g.remainder y + g.width y := by
  unfold axisStart Grid.width
  by_cases h : y < g.remainder
  · rw [ite_eq_left h, min_eq_left h.le, min_eq_left (by omega)]
    ring
  · rw [ite_eq_right h, min_eq_right (by omega), min_eq_right (by omega)]
    ring

theorem start_end (g : Grid) (hg : g.Legal) :
    axisStart g.L g.remainder g.coarse = g.fine := by
  unfold axisStart
  rw [min_eq_right hg.2.2.2.2]
  unfold Grid.remainder
  have := hg.2.2.1
  omega

theorem index_eq_of_interval {g : Grid} (hg : g.Legal) {x y : ℕ}
    (hlo : axisStart g.L g.remainder y ≤ x)
    (hhi : x < axisStart g.L g.remainder (y + 1)) :
    axisIndex g.L g.remainder x = y := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have h := axis_le (r := g.remainder) (x := x) hL
  have hm := (start_strict (r := g.remainder) hL).monotone
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hm (show axisIndex g.L g.remainder x + 1 ≤ y by omega)
    omega
  · have := hm (show y + 1 ≤ axisIndex g.L g.remainder x by omega)
    omega

theorem axis_in_block (g : Grid) (hg : g.Legal) (y : ZMod g.coarse)
    (k : ℕ) (hk : k < g.width y.val) :
    axisStart g.L g.remainder y.val + k < g.fine ∧
      axisIndex g.L g.remainder (axisStart g.L g.remainder y.val + k) = y.val := by
  have hhi : axisStart g.L g.remainder y.val + k <
      axisStart g.L g.remainder (y.val + 1) := by rw [start_succ]; omega
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hle := (start_strict (r := g.remainder) hL).monotone
    (show y.val + 1 ≤ g.coarse by have := ZMod.val_lt y; omega)
  rw [start_end g hg] at hle
  exact ⟨hhi.trans_le hle, index_eq_of_interval hg (by omega) hhi⟩

private theorem axis_next (g : Grid) (hg : g.Legal) (a : ZMod g.fine) :
    ((axisIndex g.L g.remainder (a + 1).val : ℕ) : ZMod g.coarse) =
      (axisIndex g.L g.remainder a.val : ZMod g.coarse) ∨
    ((axisIndex g.L g.remainder (a + 1).val : ℕ) : ZMod g.coarse) =
      (axisIndex g.L g.remainder a.val : ZMod g.coarse) + 1 := by
  let y := axisIndex g.L g.remainder a.val
  have hy : y < g.coarse := axis_lt hg (ZMod.val_lt a)
  have hL : 0 < g.L := by have := hg.2.1; omega
  obtain ⟨hlo, hhi⟩ := axis_le (r := g.remainder) (x := a.val) hL
  change axisStart g.L g.remainder y ≤ a.val at hlo
  change a.val < axisStart g.L g.remainder (y + 1) at hhi
  have hval : (a + 1).val = (a.val + 1) % g.fine := by
    rw [← ZMod.natCast_zmod_val a, ← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
    simp
  by_cases hwrap : a.val + 1 = g.fine
  · have hyend : y + 1 = g.coarse := by
      by_contra hne
      have hh := start_strict (r := g.remainder) hL (show y + 1 < g.coarse by omega)
      rw [start_end g hg] at hh
      omega
    have hz : (a + 1).val = 0 := by rw [hval, hwrap, Nat.mod_self]
    have hiz : axisIndex g.L g.remainder 0 = 0 := by
      unfold axisIndex
      split <;> simp
    right
    rw [hz, hiz, Nat.cast_zero, ← Nat.cast_one, ← Nat.cast_add]
    change (0 : ZMod g.coarse) = ((y + 1 : ℕ) : ZMod g.coarse)
    rw [hyend, ZMod.natCast_self]
  · have hav : a.val + 1 < g.fine := by have := ZMod.val_lt a; omega
    rw [hval, Nat.mod_eq_of_lt hav]
    by_cases hstay : a.val + 1 < axisStart g.L g.remainder (y + 1)
    · left
      rw [index_eq_of_interval hg (y := y) (by omega) hstay]
    · have he : a.val + 1 = axisStart g.L g.remainder (y + 1) := by omega
      have hs := start_strict (r := g.remainder) hL (show y + 1 < y + 1 + 1 by omega)
      right
      rw [index_eq_of_interval hg (y := y + 1) (by omega) (by omega), Nat.cast_add, Nat.cast_one]

theorem index_step (g : Grid) (hg : g.Legal) (x : g.X) (μ : Fin 2) :
    siteDist (g.index x) (g.index (x + step g.fine g.fine μ)) ≤ 1 := by
  have he : g.index (x + step g.fine g.fine μ) = g.index x ∨
      g.index (x + step g.fine g.fine μ) = g.index x + step g.coarse g.coarse μ := by
    fin_cases μ
    · rcases axis_next g hg x.1 with h | h
      · left; exact Prod.ext (by simpa [Grid.index, step] using h) (by simp [Grid.index, step])
      · right; exact Prod.ext (by simpa [Grid.index, step] using h) (by simp [Grid.index, step])
    · rcases axis_next g hg x.2 with h | h
      · left; exact Prod.ext (by simp [Grid.index, step]) (by simpa [Grid.index, step] using h)
      · right; exact Prod.ext (by simp [Grid.index, step]) (by simpa [Grid.index, step] using h)
  rcases he with h | h
  · rw [h]; simp [siteDist]
  · rw [h]; exact dist_step_le (g.index x, μ)

theorem Q_nonneg (g : Grid) {φ : ℝ → ℝ} (hφ : IsBump φ) (Y : g.Y) (x : g.X) :
    0 ≤ g.Q φ Y x := by
  have hr (z : g.X) : 0 ≤ g.raw φ Y z := by
    unfold Grid.raw
    split
    · exact mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
    · norm_num
  exact div_nonneg (hr x) (Finset.sum_nonneg fun z _ => hr z)

theorem Q_support (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (x : g.X)
    (h : g.Q φ Y x ≠ 0) : g.index x = Y := by
  by_contra he
  exact h (by simp [Grid.Q, Grid.raw, he])

theorem Q_sum_of_mean_ne_zero {n : ℕ} (g : Grid) (φ : ℝ → ℝ)
    (q : Config g.X n) (Y : g.Y) (h : g.mean φ q Y ≠ 0) :
    ∑ x, g.Q φ Y x = 1 := by
  have hn : (∑ x, g.raw φ Y x) ≠ 0 := by
    intro he
    apply h
    simp [Grid.mean, Grid.Q, he]
  simp only [Grid.Q, ← Finset.sum_div, div_self hn]

end SigmaModel.CompactTransfer

