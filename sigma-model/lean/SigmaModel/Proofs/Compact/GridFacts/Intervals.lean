module
public import SigmaModel.Defs.Compact.Grid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Interval facts for the cut grid (P2:L887, L973–978).
-/

public section

namespace SigmaModel.CompactGridFacts
open Compact

theorem axisIndex_interval {L r x : ℕ} (hL : 0 < L) :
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

theorem axisIndex_lt {g : Grid} (hg : g.Legal) {x : ℕ} (hx : x < g.fine) :
    axisIndex g.L g.remainder x < g.coarse := by
  obtain ⟨_, hL, hle, _, hr⟩ := hg
  have h := (axisIndex_interval (L := g.L) (r := g.remainder) (x := x) (by omega)).1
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
    rw [ZMod.val_natCast_of_lt (axisIndex_lt hg (ZMod.val_lt x.1))]
    exact axisIndex_interval hL
  · simp only [Grid.index, Fin.mk_one, one_ne_zero, ite_false]
    rw [ZMod.val_natCast_of_lt (axisIndex_lt hg (ZMod.val_lt x.2))]
    exact axisIndex_interval hL

theorem start_strict {L r : ℕ} (hL : 0 < L) : StrictMono (axisStart L r) := by
  apply strictMono_nat_of_lt_succ
  intro y
  unfold axisStart
  rw [Nat.mul_succ]
  have hm : min y r ≤ min (y + 1) r := min_le_min_right r (Nat.le_succ y)
  omega

theorem axisStart_end {g : Grid} (hg : g.Legal) :
    axisStart g.L g.remainder g.coarse = g.fine := by
  rw [axisStart, min_eq_right hg.2.2.2.2, Grid.remainder]
  exact Nat.add_sub_of_le hg.2.2.1

theorem start_succ (g : Grid) (y : ℕ) :
    axisStart g.L g.remainder (y + 1) = axisStart g.L g.remainder y + g.width y := by
  unfold axisStart Grid.width
  rw [Nat.mul_succ]
  split_ifs with hy
  · rw [min_eq_left hy.le, min_eq_left (by omega)]
    omega
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
    omega

theorem axisIndex_eq {L r x y : ℕ} (hL : 0 < L) (hlo : axisStart L r y ≤ x)
    (hhi : x < axisStart L r (y + 1)) : axisIndex L r x = y := by
  have h := axisIndex_interval (r := r) (x := x) hL
  have hs := start_strict (r := r) hL
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact (not_lt_of_ge (hs.monotone (Nat.succ_le_of_lt hlt))) (hlo.trans_lt h.2)
  · exact (not_lt_of_ge (hs.monotone (Nat.succ_le_of_lt hgt))) (h.1.trans_lt hhi)

end SigmaModel.CompactGridFacts
