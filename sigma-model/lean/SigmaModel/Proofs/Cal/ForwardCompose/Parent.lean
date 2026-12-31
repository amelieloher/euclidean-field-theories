module

public import SigmaModel.Defs.Compact.Grid
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Distances under the parent map of one observation

For `CalForwardCompose` (P2:L4642–4643): every block of a grid has between `L` and `L+1` sites
per axis. So the parent map divides distances by `L`, and two children of sites at distance `δ`
have distance at most `Lδ`, both up to an additive multiple of `L`, also across the cut.
-/

public section

namespace SigmaModel.CalForwardCompose

open Compact

/-- The grid of one observation: `fine = L * coarse + remainder` with a short remainder. -/
@[expose] def GoodGrid (g : Grid) : Prop :=
  10 ≤ g.L ∧ g.L * g.coarse ≤ g.fine ∧ g.remainder < g.L ∧ g.remainder ≤ g.coarse

/-- One axis of the parent map. -/
@[expose] def axisParent (g : Grid) (x : ZMod g.fine) : ZMod g.coarse :=
  (axisIndex g.L g.remainder x.val : ZMod g.coarse)

theorem index_eq (g : Grid) (x : g.X) : g.index x = (axisParent g x.1, axisParent g x.2) := rfl

theorem fine_eq {g : Grid} (h : GoodGrid g) : g.fine = g.L * g.coarse + g.remainder := by
  have := h.2.1
  unfold Grid.remainder
  omega

theorem axisIndex_bounds {L r C x : ℕ} (hr : r < L) (hrC : r ≤ C) (hx : x < L * C + r) :
    axisIndex L r x < C ∧ L * axisIndex L r x ≤ x ∧ x ≤ L * axisIndex L r x + 2 * L := by
  have hL : 0 < L := by omega
  unfold axisIndex
  split_ifs with h
  · have h1 : x / (L + 1) < r := Nat.div_lt_of_lt_mul h
    have h2 := Nat.div_add_mod x (L + 1)
    have h3 := Nat.mod_lt x (show 0 < L + 1 by omega)
    generalize x / (L + 1) = q at h1 h2 ⊢
    generalize x % (L + 1) = m at h2 h3
    have h4 : (L + 1) * q = L * q + q := by ring
    refine ⟨h1.trans_le hrC, ?_, ?_⟩ <;> omega
  · have h0 : r ≤ x := by
      have : r ≤ (L + 1) * r := Nat.le_mul_of_pos_left r (Nat.succ_pos L)
      omega
    have h1 : (x - r) / L < C := Nat.div_lt_of_lt_mul (by omega)
    have h2 := Nat.div_add_mod (x - r) L
    have h3 := Nat.mod_lt (x - r) hL
    refine ⟨h1, ?_, ?_⟩ <;> omega

theorem parent_val_bounds {g : Grid} (h : GoodGrid g) (x : ZMod g.fine) :
    (axisParent g x).val = axisIndex g.L g.remainder x.val ∧
      g.L * axisIndex g.L g.remainder x.val ≤ x.val ∧
      x.val ≤ g.L * axisIndex g.L g.remainder x.val + 2 * g.L := by
  have hx : x.val < g.L * g.coarse + g.remainder := fine_eq h ▸ ZMod.val_lt x
  obtain ⟨h1, h2, h3⟩ := axisIndex_bounds h.2.2.1 h.2.2.2 hx
  exact ⟨ZMod.val_natCast_of_lt h1, h2, h3⟩

/-- A lift of a difference bounds the distance on the torus. -/
theorem natAbs_valMinAbs_le_of_cast {R : ℕ} [NeZero R] {a : ZMod R} {z : ℤ}
    (h : (z : ZMod R) = a) : a.valMinAbs.natAbs ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two R _ _ (by rw [ZMod.coe_valMinAbs, h]) (ZMod.natAbs_valMinAbs_le _)

private theorem shift_bound {q r L : ℤ} (hr : 0 ≤ r) (hrL : r ≤ L) (h1 : -1 ≤ q) (h2 : q ≤ 1) :
    -L ≤ q * r ∧ q * r ≤ L := by
  have a : -1 * r ≤ q * r := Int.mul_le_mul_of_nonneg_right h1 hr
  have b : q * r ≤ 1 * r := Int.mul_le_mul_of_nonneg_right h2 hr
  omega

private theorem quotient_range {q F y : ℤ} (hF : 0 < F) (h0 : -F < y - q * F)
    (h1 : y - q * F < F) (h2 : -F ≤ y) (h3 : y < 2 * F) : -2 < q ∧ q < 3 := by
  constructor
  · by_contra h
    have : q * F ≤ -2 * F := Int.mul_le_mul_of_nonneg_right (by omega) hF.le
    omega
  · by_contra h
    have : 3 * F ≤ q * F := Int.mul_le_mul_of_nonneg_right (by omega) hF.le
    omega

/-- The parent map divides the distance on an axis by `L`. -/
theorem axis_contract {g : Grid} (h : GoodGrid g) (x u : ZMod g.fine) :
    g.L * (axisParent g x - axisParent g u).valMinAbs.natAbs ≤
      (x - u).valMinAbs.natAbs + 3 * g.L := by
  obtain ⟨-, hx2, hx3⟩ := parent_val_bounds h x
  obtain ⟨-, hu2, hu3⟩ := parent_val_bounds h u
  set aX := axisIndex g.L g.remainder x.val with haX
  set aU := axisIndex g.L g.remainder u.val with haU
  set k : ℤ := (x - u).valMinAbs with hk
  have hcast : ((u.val : ℤ) + k : ZMod g.fine) = ((x.val : ℤ) : ZMod g.fine) := by
    push_cast
    rw [hk, ZMod.coe_valMinAbs, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hdvd : (g.fine : ℤ) ∣ (u.val : ℤ) + k - x.val := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (x.val : ℤ) ((u.val : ℤ) + k) g.fine).mp
      (by exact_mod_cast hcast.symm)
    exact this
  obtain ⟨q, hq⟩ := hdvd
  have hF : (g.fine : ℤ) = g.L * g.coarse + g.remainder := by exact_mod_cast fine_eq h
  have hFpos : (0 : ℤ) < g.fine := by
    have := NeZero.pos g.fine
    omega
  have hkF : k.natAbs ≤ g.fine / 2 := ZMod.natAbs_valMinAbs_le _
  have hxF : x.val < g.fine := ZMod.val_lt x
  have huF : u.val < g.fine := ZMod.val_lt u
  have hqF : q * g.fine = (u.val : ℤ) + k - x.val := by rw [hq, mul_comm]
  have hq1 : -1 ≤ q ∧ q ≤ 1 := by
    constructor
    · by_contra hc
      have : q * g.fine ≤ -2 * g.fine := Int.mul_le_mul_of_nonneg_right (by omega) hFpos.le
      omega
    · by_contra hc
      have : 2 * (g.fine : ℤ) ≤ q * g.fine := Int.mul_le_mul_of_nonneg_right (by omega) hFpos.le
      omega
  set P : ℤ := q * g.coarse + aX with hP
  have hclass : (((P - aU : ℤ)) : ZMod g.coarse) = axisParent g x - axisParent g u := by
    rw [hP]
    push_cast [ZMod.natCast_self]
    simp only [axisParent, ← haX, ← haU]
    ring
  have hle := natAbs_valMinAbs_le_of_cast hclass
  have hr : (0 : ℤ) ≤ g.remainder ∧ (g.remainder : ℤ) ≤ g.L := by
    have := h.2.2.1
    omega
  have hqr := shift_bound hr.1 hr.2 hq1.1 hq1.2
  have hL : (g.L : ℤ) * (P - aU) =
      k + ((u.val : ℤ) - g.L * aU) - ((x.val : ℤ) - g.L * aX) - q * g.remainder := by
    have : q * (g.fine : ℤ) = q * (g.L * g.coarse) + q * g.remainder := by rw [hF]; ring
    rw [hP]
    linear_combination hqF - this
  have hb : ((g.L : ℤ) * (P - aU)).natAbs ≤ k.natAbs + 3 * g.L := by
    have e1 : ((g.L * aX : ℕ) : ℤ) = (g.L : ℤ) * aX := Nat.cast_mul _ _
    have e2 : ((g.L * aU : ℕ) : ℤ) = (g.L : ℤ) * aU := Nat.cast_mul _ _
    omega
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hb
  exact (Nat.mul_le_mul_left _ hle).trans hb

/-- Children of nearby sites are nearby on an axis. -/
theorem axis_expand {g : Grid} (h : GoodGrid g) (x u : ZMod g.fine) :
    (x - u).valMinAbs.natAbs ≤
      g.L * (axisParent g x - axisParent g u).valMinAbs.natAbs + 3 * g.L := by
  obtain ⟨hx1, hx2, hx3⟩ := parent_val_bounds h x
  obtain ⟨hu1, hu2, hu3⟩ := parent_val_bounds h u
  set aX := axisIndex g.L g.remainder x.val with haX
  set aU := axisIndex g.L g.remainder u.val with haU
  set k : ℤ := (axisParent g x - axisParent g u).valMinAbs with hk
  have hcast : ((aU : ℤ) + k : ZMod g.coarse) = ((aX : ℤ) : ZMod g.coarse) := by
    push_cast
    rw [hk, ZMod.coe_valMinAbs]
    simp only [axisParent, ← haX, ← haU]
    ring
  have hdvd : (g.coarse : ℤ) ∣ (aU : ℤ) + k - aX := by
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (aX : ℤ) ((aU : ℤ) + k) g.coarse).mp
      (by exact_mod_cast hcast.symm)
  obtain ⟨q, hq⟩ := hdvd
  have hCpos : (0 : ℤ) < g.coarse := by
    have := NeZero.pos g.coarse
    omega
  have hkC : k.natAbs ≤ g.coarse / 2 := ZMod.natAbs_valMinAbs_le _
  have haXC : aX < g.coarse := hx1 ▸ ZMod.val_lt _
  have haUC : aU < g.coarse := hu1 ▸ ZMod.val_lt _
  have hqC : q * g.coarse = (aU : ℤ) + k - aX := by rw [hq, mul_comm]
  have hq1 : -1 ≤ q ∧ q ≤ 1 := by
    constructor
    · by_contra hc
      have : q * g.coarse ≤ -2 * g.coarse := Int.mul_le_mul_of_nonneg_right (by omega) hCpos.le
      omega
    · by_contra hc
      have : 2 * (g.coarse : ℤ) ≤ q * g.coarse :=
        Int.mul_le_mul_of_nonneg_right (by omega) hCpos.le
      omega
  have hF : (g.fine : ℤ) = g.L * g.coarse + g.remainder := by exact_mod_cast fine_eq h
  set z : ℤ := (x.val : ℤ) + q * g.fine - u.val with hz
  have hclass : ((z : ℤ) : ZMod g.fine) = x - u := by
    rw [hz]
    push_cast [ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  have hle := natAbs_valMinAbs_le_of_cast hclass
  have hr : (0 : ℤ) ≤ g.remainder ∧ (g.remainder : ℤ) ≤ g.L := by
    have := h.2.2.1
    omega
  have hqr := shift_bound hr.1 hr.2 hq1.1 hq1.2
  have hzL : z = (g.L : ℤ) * k + q * g.remainder + ((x.val : ℤ) - g.L * aX)
      - ((u.val : ℤ) - g.L * aU) := by
    rw [hz]
    linear_combination (g.L : ℤ) * hqC + q * hF
  have hb : z.natAbs ≤ ((g.L : ℤ) * k).natAbs + 3 * g.L := by
    have e1 : ((g.L * aX : ℕ) : ℤ) = (g.L : ℤ) * aX := Nat.cast_mul _ _
    have e2 : ((g.L * aU : ℕ) : ℤ) = (g.L : ℤ) * aU := Nat.cast_mul _ _
    omega
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hb
  exact hle.trans hb

theorem parent_contract {g : Grid} (h : GoodGrid g) (x u : g.X) :
    g.L * siteDist (g.index x) (g.index u) ≤ siteDist x u + 6 * g.L := by
  have h1 := axis_contract h x.1 u.1
  have h2 := axis_contract h x.2 u.2
  simp only [siteDist, index_eq, Nat.mul_add]
  omega

theorem parent_expand {g : Grid} (h : GoodGrid g) (x u : g.X) :
    siteDist x u ≤ g.L * siteDist (g.index x) (g.index u) + 6 * g.L := by
  have h1 := axis_expand h x.1 u.1
  have h2 := axis_expand h x.2 u.2
  simp only [siteDist, index_eq, Nat.mul_add]
  omega

theorem parent_surjective {g : Grid} (h : GoodGrid g) : Function.Surjective g.index := by
  have key : ∀ Y : ZMod g.coarse, ∃ x : ZMod g.fine, axisParent g x = Y := by
    intro Y
    have hL : 0 < g.L := by have := h.1; omega
    have hY : Y.val < g.coarse := ZMod.val_lt Y
    set n := g.L * Y.val + min Y.val g.remainder with hn
    have hnF : n < g.fine := by
      have : g.L * (Y.val + 1) ≤ g.L * g.coarse := Nat.mul_le_mul_left _ hY
      have := h.2.1
      have := h.2.2.1
      rw [Nat.mul_add] at *
      omega
    have hidx : axisIndex g.L g.remainder n = Y.val := by
      unfold axisIndex
      by_cases hr : Y.val < g.remainder
      · have e : n = (g.L + 1) * Y.val := by
          rw [hn, Nat.min_eq_left hr.le]
          ring
        have : (g.L + 1) * Y.val < (g.L + 1) * g.remainder :=
          Nat.mul_lt_mul_of_pos_left hr (Nat.succ_pos _)
        rw [ite_eq_left (e ▸ this), e, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
      · have e : n = g.L * Y.val + g.remainder := by
          rw [hn, Nat.min_eq_right (by omega)]
        have h1 : g.L * g.remainder ≤ g.L * Y.val := Nat.mul_le_mul_left _ (by omega)
        have h2 : (g.L + 1) * g.remainder = g.L * g.remainder + g.remainder := by ring
        rw [ite_eq_right (by omega), e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hL]
    refine ⟨(n : ZMod g.fine), ?_⟩
    rw [axisParent, ZMod.val_natCast_of_lt hnF, hidx, ZMod.natCast_zmod_val]
  intro Y
  obtain ⟨a, ha⟩ := key Y.1
  obtain ⟨b, hb⟩ := key Y.2
  exact ⟨(a, b), by rw [index_eq, ha, hb]⟩

end SigmaModel.CalForwardCompose
