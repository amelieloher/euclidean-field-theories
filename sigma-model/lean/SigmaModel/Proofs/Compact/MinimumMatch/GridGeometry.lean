module

public import SigmaModel.Defs.Compact.Grid
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import Mathlib.Tactic.FinCases

/-! Geometry of the cut blocks used in P2:L1068–1074.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Finset

private theorem axis_le {L r x : ℕ} (hL : 0 < L) :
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

private theorem axis_lt {g : Grid} (hg : g.Legal) {x : ℕ} (hx : x < g.fine) :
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

theorem block_card_bound (g : Grid) (hg : g.Legal) (Y : g.Y) :
    (g.block Y).card ≤ (g.L + 1)^2 := by
  classical
  let f (x : g.X) := (x.1.val - axisStart g.L g.remainder Y.1.val,
    x.2.val - axisStart g.L g.remainder Y.2.val)
  have hwidth (i : ℕ) : axisStart g.L g.remainder (i + 1) ≤
      axisStart g.L g.remainder i + (g.L + 1) := by
    unfold axisStart
    rw [Nat.mul_succ]
    omega
  have hmem (x : g.X) (hx : x ∈ g.block Y) : g.index x = Y := by
    simpa [Grid.block] using hx
  have hcoord (x : g.X) (hx : x ∈ g.block Y) :
      axisStart g.L g.remainder Y.1.val ≤ x.1.val ∧
      x.1.val < axisStart g.L g.remainder Y.1.val + (g.L+1) ∧
      axisStart g.L g.remainder Y.2.val ≤ x.2.val ∧
      x.2.val < axisStart g.L g.remainder Y.2.val + (g.L+1) := by
    have h₁ := partition_index g hg x 0
    have h₂ := partition_index g hg x 1
    simp [hmem x hx] at h₁ h₂
    have := hwidth Y.1.val
    have := hwidth Y.2.val
    omega
  calc
    _ ≤ ((range (g.L+1)) ×ˢ (range (g.L+1))).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        have hh := hcoord x hx
        simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, f]
        omega
      · intro x hx y hy he
        have h₁ := hcoord x hx
        have h₂ := hcoord y hy
        have he₁ := congrArg Prod.fst he
        have he₂ := congrArg Prod.snd he
        dsimp [f] at he₁ he₂
        exact Prod.ext (ZMod.val_injective _ (by omega)) (ZMod.val_injective _ (by omega))
    _ = _ := by simp [pow_two]

/-- Summation of a nonnegative block weight over the fine sites. -/
theorem block_sum_le (g : Grid) (hg : g.Legal) (v : g.Y → ℝ) (hv : ∀ Y, 0 ≤ v Y) :
    ∑ x, v (g.index x) ≤ ((g.L + 1 : ℕ) : ℝ)^2 * ∑ Y, v Y := by
  classical
  rw [← sum_fiberwise univ g.index, mul_sum]
  refine sum_le_sum fun Y _ => ?_
  have he : (∑ i with g.index i = Y, v (g.index i)) = ∑ _i ∈ g.block Y, v Y := by
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  rw [he, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hv Y)
  exact_mod_cast block_card_bound g hg Y

private theorem start_strict {L r : ℕ} (hL : 0 < L) : StrictMono (axisStart L r) := by
  intro a b hab
  unfold axisStart
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hab hL) (min_le_min_right _ hab.le)

private theorem axis_end {g : Grid} (hg : g.Legal) :
    axisStart g.L g.remainder g.coarse = g.fine := by
  unfold axisStart
  rw [min_eq_right hg.2.2.2.2]
  unfold Grid.remainder
  have := hg.2.2.1
  omega

theorem axis_eq {L r x y : ℕ} (hL : 0 < L) (hlo : axisStart L r y ≤ x)
    (hhi : x < axisStart L r (y + 1)) : axisIndex L r x = y := by
  obtain ⟨hl, hh⟩ := axis_le (r := r) (x := x) hL
  have hs := start_strict (r := r) hL
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge (hlo.trans' (hs.monotone (show axisIndex L r x + 1 ≤ y by omega)))) hh
  · exact (not_lt_of_ge (hl.trans' (hs.monotone (show y + 1 ≤ axisIndex L r x by omega)))) hhi

private theorem axis_next {g : Grid} (hg : g.Legal) (a : ZMod g.fine) :
    let y : ZMod g.coarse := axisIndex g.L g.remainder a.val
    let z : ZMod g.coarse := axisIndex g.L g.remainder (a + 1).val
    z = y ∨ z = y + 1 := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hfine : 1 < g.fine := by
    have h := hg.2.2.1
    have h₁ := hg.1
    have h₂ := hg.2.1
    nlinarith
  let : Fact (1 < g.fine) := ⟨hfine⟩
  have ha := ZMod.val_lt a
  have hb := axis_lt hg ha
  have hp := axis_le (r := g.remainder) (x := a.val) hL
  have hs := start_strict (r := g.remainder) hL
  let y := axisIndex g.L g.remainder a.val
  change axisIndex g.L g.remainder (a + 1).val = (y : ZMod g.coarse) ∨
    (axisIndex g.L g.remainder (a + 1).val : ZMod g.coarse) = y + 1
  change y < g.coarse at hb
  change axisStart g.L g.remainder y ≤ a.val ∧
    a.val < axisStart g.L g.remainder (y + 1) at hp
  rw [ZMod.val_add, ZMod.val_one]
  by_cases hwrap : a.val + 1 < g.fine
  · rw [Nat.mod_eq_of_lt hwrap]
    by_cases hstay : a.val + 1 < axisStart g.L g.remainder (y + 1)
    · left
      rw [axis_eq hL (by omega : axisStart g.L g.remainder y ≤ a.val + 1) hstay]
    · right
      have he : a.val + 1 = axisStart g.L g.remainder (y + 1) := by omega
      rw [axis_eq hL he.ge (he ▸ hs (Nat.lt_succ_self (y + 1)))]
      push_cast
      rfl
  · right
    have he : a.val + 1 = g.fine := by omega
    have hy : y + 1 = g.coarse := by
      by_contra h
      have hlt : y + 1 < g.coarse := by omega
      have hc := hs hlt
      rw [axis_end hg] at hc
      omega
    rw [he, Nat.mod_self, axis_eq (y := 0) hL (by simp [axisStart])
      (by simp [axisStart, hL])]
    norm_cast
    rw [hy, ZMod.natCast_self]

theorem index_step {g : Grid} (hg : g.Legal) (x : g.X) (μ : Fin 2) :
    siteDist (g.index x) (g.index (x + step g.fine g.fine μ)) ≤ 1 := by
  have h (y : g.Y) : siteDist y y ≤ 1 := by simp [siteDist]
  fin_cases μ
  · have ha := axis_next hg x.1
    dsimp only at ha
    change siteDist (g.index x) (g.index (x + (1, 0))) ≤ 1
    simp only [Grid.index, Prod.fst_add, Prod.snd_add, add_zero]
    rcases ha with ha | ha
    · rw [ha]
      exact h _
    · rw [ha]
      simpa [step] using Bg.PathGeometry.dist_step_le
        (((axisIndex g.L g.remainder x.1.val : ZMod g.coarse),
          (axisIndex g.L g.remainder x.2.val : ZMod g.coarse)), 0)
  · have ha := axis_next hg x.2
    dsimp only at ha
    change siteDist (g.index x) (g.index (x + (0, 1))) ≤ 1
    simp only [Grid.index, Prod.fst_add, Prod.snd_add, add_zero]
    rcases ha with ha | ha
    · rw [ha]
      exact h _
    · rw [ha]
      simpa [step] using Bg.PathGeometry.dist_step_le
        (((axisIndex g.L g.remainder x.1.val : ZMod g.coarse),
          (axisIndex g.L g.remainder x.2.val : ZMod g.coarse)), 1)

/-- The parent map contracts graph distances. -/
theorem index_dist_le (g : Grid) (hg : g.Legal) (x y : g.X) :
    siteDist (g.index x) (g.index y) ≤ siteDist x y := by
  open Bg Bg.PathGeometry in
  let z := centeredSite (y - x)
  have hstep (a : g.X) (u : Fin 2 × Bool) :
      siteDist (g.index a) (g.index (a + reduceSite g.fine g.fine (signedStep u))) ≤ 1 := by
    rw [Bg.PathGeometry.reduce_signed]
    rcases u with ⟨i, b⟩
    cases b
    · simp only [Bool.false_eq_true, ite_false, ← sub_eq_add_neg]
      rw [Bg.PathGeometry.dist_comm]
      have h := index_step hg (a - step g.fine g.fine i) i
      rwa [sub_add_cancel] at h
    · simpa using index_step hg a i
  let vertex (j : ℕ) := x + Bg.reduceSite g.fine g.fine (Bg.pathOffset z j)
  have hpath : ∀ j ≤ (Bg.coordinatePath z).length,
      siteDist (g.index x) (g.index (vertex j)) ≤ j := by
    intro j
    induction j with
    | zero =>
      have he : vertex 0 = x := by
        simp [vertex, Bg.PathGeometry.offset_zero, Bg.reduceSite, ← Prod.zero_eq_mk]
      simp [he, siteDist]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hj' : j < (Bg.coordinatePath z).length := by omega
      have he : vertex (j + 1) = vertex j +
            Bg.reduceSite g.fine g.fine (Bg.signedStep ((Bg.coordinatePath z).get ⟨j, hj'⟩)) := by
        dsimp only [vertex]
        rw [Bg.PathGeometry.offset_succ z ⟨j, hj'⟩]
        simp [Bg.reduceSite, add_assoc]
      rw [he]
      exact (Bg.PathGeometry.dist_triangle _ _ _).trans
        (Nat.add_le_add hprev (hstep _ _))
  have h := hpath _ le_rfl
  dsimp only [vertex, z] at h
  rwa [Bg.PathGeometry.offset_end, Bg.PathGeometry.reduce_centered, add_sub_cancel,
    Bg.PathGeometry.path_length] at h

end SigmaModel.CompactMinimumComparison
