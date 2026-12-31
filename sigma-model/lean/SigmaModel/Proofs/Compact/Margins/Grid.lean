module

public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths

/-! Cut-grid intervals and block means for the margins, P2:L887–889, L1162–1164.
-/

public section

namespace SigmaModel.CompactMargins
open Compact
open Bg Bg.PathGeometry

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

theorem start_succ (g : Grid) (y : ℕ) :
    axisStart g.L g.remainder (y + 1) =
      axisStart g.L g.remainder y + g.width y := by
  unfold axisStart Grid.width
  by_cases h : y < g.remainder
  · rw [ite_eq_left h, min_eq_left h.le, min_eq_left (by omega)]
    ring
  · rw [ite_eq_right h, min_eq_right (by omega), min_eq_right (by omega)]
    ring

theorem start_strict {L r : ℕ} (hL : 0 < L) : StrictMono (axisStart L r) := by
  intro a b hab
  unfold axisStart
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hab hL)
    (min_le_min_right _ hab.le)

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

theorem start_end (g : Grid) (hg : g.Legal) :
    axisStart g.L g.remainder g.coarse = g.fine := by
  unfold axisStart
  rw [min_eq_right hg.2.2.2.2]
  unfold Grid.remainder
  have := hg.2.2.1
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

theorem Q_zero_of_outside (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (x : g.X)
    (h : g.index x ≠ Y) : g.Q φ Y x = 0 := by
  simp [Grid.Q, Grid.raw, h]

theorem Q_nonneg (g : Grid) {φ : ℝ → ℝ} (hφ : IsBump φ) (Y : g.Y) (x : g.X) :
    0 ≤ g.Q φ Y x := by
  have hr (z : g.X) : 0 ≤ g.raw φ Y z := by
    unfold Grid.raw
    split
    · exact mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
    · norm_num
  exact div_nonneg (hr x) (Finset.sum_nonneg fun z _ => hr z)

private theorem middle_coord (g : Grid) (hL : 10 ≤ g.L) (y : ℕ) :
    |g.coord y (axisStart g.L g.remainder y + g.width y / 2)| ≤ (1 / 10 : ℝ) := by
  have hw : 10 ≤ g.width y := by unfold Grid.width; omega
  have hw' : 0 < (g.width y : ℝ) := by positivity
  have h₁ : (g.width y : ℝ) - 1 ≤ 2 * (g.width y / 2 : ℕ) := by
    have hh : (g.width y : ℝ) ≤ 2 * ((g.width y / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show g.width y ≤ 2 * (g.width y / 2) + 1 by omega)
    linarith
  have h₂ : 2 * ((g.width y / 2 : ℕ) : ℝ) ≤ g.width y := by
    exact_mod_cast (show 2 * (g.width y / 2) ≤ g.width y by omega)
  unfold Grid.coord
  push_cast
  rw [abs_div, abs_of_pos hw', div_le_iff₀ hw']
  apply abs_le.mpr
  constructor <;> linarith [show (10 : ℝ) ≤ g.width y by exact_mod_cast hw]

theorem Q_sum (g : Grid) (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (Y : g.Y) :
    ∑ x, g.Q φ Y x = 1 := by
  let a := axisStart g.L g.remainder Y.1.val + g.width Y.1.val / 2
  let b := axisStart g.L g.remainder Y.2.val + g.width Y.2.val / 2
  have hmid (y : ℕ) : g.width y / 2 < g.width y := by
    have : 10 ≤ g.width y := by unfold Grid.width; omega
    omega
  obtain ⟨ha, hai⟩ := axis_in_block g hg Y.1 _ (hmid _)
  obtain ⟨hb, hbi⟩ := axis_in_block g hg Y.2 _ (hmid _)
  let z : g.X := (a, b)
  have hz₁ : z.1.val = a := ZMod.val_natCast_of_lt ha
  have hz₂ : z.2.val = b := ZMod.val_natCast_of_lt hb
  have hidx : g.index z = Y := by
    unfold Grid.index
    rw [hz₁, hz₂, hai, hbi]
    simp
  have hpos : 0 < g.raw φ Y z := by
    rw [Grid.raw, ite_eq_left hidx, hz₁, hz₂]
    apply mul_pos <;> apply hφ.pos
    · exact (middle_coord g hL Y.1.val).trans (by norm_num)
    · exact (middle_coord g hL Y.2.val).trans (by norm_num)
  have hr (x : g.X) : 0 ≤ g.raw φ Y x := by
    unfold Grid.raw
    split
    · exact mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
    · norm_num
  have hsum : 0 < ∑ x, g.raw φ Y x :=
    hpos.trans_le (Finset.single_le_sum (fun x _ => hr x) (Finset.mem_univ z))
  simp only [Grid.Q, ← Finset.sum_div, div_self hsum.ne']

theorem mean_sub_le {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) {n : ℕ} (q : Config g.X n) (Y : g.Y)
    (v : Amb n) {u : ℝ} (h : ∀ x, g.index x = Y → ‖(q x : Amb n) - v‖ ≤ u) :
    ‖g.mean φ q Y - v‖ ≤ u := by
  have hs := Q_sum g hg hL hφ Y
  have he : g.mean φ q Y - v =
      ∑ x, g.Q φ Y x • ((q x : Amb n) - v) := by
    simp only [Grid.mean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
  rw [he]
  calc
    _ ≤ ∑ x, ‖g.Q φ Y x • ((q x : Amb n) - v)‖ := norm_sum_le _ _
    _ ≤ ∑ x, g.Q φ Y x * u := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_smul, Real.norm_of_nonneg (Q_nonneg g hφ Y x)]
      by_cases hx : g.index x = Y
      · exact mul_le_mul_of_nonneg_left (h x hx) (Q_nonneg g hφ Y x)
      · rw [Q_zero_of_outside g φ Y x hx, zero_mul, zero_mul]
    _ = u := by rw [← Finset.sum_mul, hs, one_mul]

theorem block_bounds (g : Grid) (hg : g.Legal) (x : g.X) :
    (axisStart g.L g.remainder (g.index x).1.val ≤ x.1.val ∧
      x.1.val < axisStart g.L g.remainder (g.index x).1.val + g.width (g.index x).1.val) ∧
    (axisStart g.L g.remainder (g.index x).2.val ≤ x.2.val ∧
      x.2.val < axisStart g.L g.remainder (g.index x).2.val + g.width (g.index x).2.val) := by
  have h₁ := partition_index g hg x 0
  have h₂ := partition_index g hg x 1
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false] at h₁ h₂
  rw [start_succ] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem block_diameter (g : Grid) (hg : g.Legal) {x y : g.X}
    (h : g.index x = g.index y) : siteDist x y ≤ 2 * g.L := by
  obtain ⟨hx₁, hx₂⟩ := block_bounds g hg x
  obtain ⟨hy₁, hy₂⟩ := block_bounds g hg y
  rw [← h] at hy₁ hy₂
  have hw (j : ℕ) : g.width j ≤ g.L + 1 := by unfold Grid.width; split <;> omega
  let z : Lattice := ![(y.1.val : ℤ) - x.1.val, (y.2.val : ℤ) - x.2.val]
  have hz : reduceSite g.fine g.fine z = y - x := by
    ext <;> simp [reduceSite, z]
  refine (dist_le_of_reduce x y z hz).trans ?_
  simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h₁ := hw (g.index x).1.val
  have h₂ := hw (g.index x).2.val
  omega

theorem block_card (g : Grid) (hg : g.Legal) (Y : g.Y) :
    (g.block Y).card ≤ (g.L + 1) ^ 2 := by
  classical
  let I := {x : g.X // x ∈ g.block Y}
  have hi (x : I) : g.index x.val = Y := (Finset.mem_filter.mp x.property).2
  have hb (x : I) := block_bounds g hg x.val
  have hw (j : ℕ) : g.width j ≤ g.L + 1 := by unfold Grid.width; split <;> omega
  let f (x : I) : Fin (g.L + 1) × Fin (g.L + 1) :=
    (⟨x.val.1.val - axisStart g.L g.remainder Y.1.val, by
        obtain ⟨h, _⟩ := hb x
        rw [hi x] at h
        have := hw Y.1.val
        omega⟩,
     ⟨x.val.2.val - axisStart g.L g.remainder Y.2.val, by
        obtain ⟨_, h⟩ := hb x
        rw [hi x] at h
        have := hw Y.2.val
        omega⟩)
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨hx₁, hx₂⟩ := hb x
    obtain ⟨hy₁, hy₂⟩ := hb y
    rw [hi x] at hx₁ hx₂
    rw [hi y] at hy₁ hy₂
    have h₁ := congrArg (fun z : Fin (g.L + 1) × Fin (g.L + 1) => z.1.val) he
    have h₂ := congrArg (fun z : Fin (g.L + 1) × Fin (g.L + 1) => z.2.val) he
    dsimp [f] at h₁ h₂
    apply Subtype.ext
    apply Prod.ext
    · exact ZMod.val_injective g.fine (by omega)
    · exact ZMod.val_injective g.fine (by omega)
  simpa [I, pow_two, Fintype.card_prod] using Fintype.card_le_of_injective f hf

private theorem axisIndex_next (g : Grid) (hg : g.Legal) (a : ZMod g.fine) :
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
      have hlt : y + 1 < g.coarse := by omega
      have hh := start_strict (r := g.remainder) hL hlt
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
    g.index (x + step g.fine g.fine μ) = g.index x ∨
      g.index (x + step g.fine g.fine μ) = g.index x + step g.coarse g.coarse μ := by
  fin_cases μ
  · rcases axisIndex_next g hg x.1 with h | h
    · left; exact Prod.ext (by simpa [Grid.index, step] using h) (by simp [Grid.index, step])
    · right; exact Prod.ext (by simpa [Grid.index, step] using h) (by simp [Grid.index, step])
  · rcases axisIndex_next g hg x.2 with h | h
    · left; exact Prod.ext (by simp [Grid.index, step]) (by simpa [Grid.index, step] using h)
    · right; exact Prod.ext (by simp [Grid.index, step]) (by simpa [Grid.index, step] using h)

theorem index_dist (g : Grid) (hg : g.Legal) (x y : g.X) :
    siteDist (g.index x) (g.index y) ≤ siteDist x y := by
  let l := (coordinatePath (centeredSite (y - x))).length
  have hstep (j : Fin l) :
      siteDist (g.index (pathVertex x y j)) (g.index (pathVertex x y (j + 1))) ≤ 1 := by
    have h := bond_vertices x y j
    split at h <;> obtain ⟨h₁, h₂⟩ := h
    · rw [← h₁, ← h₂]
      rcases index_step g hg (pathBond x y j).1 (pathBond x y j).2 with hi | hi
      · rw [hi]; simp [siteDist]
      · rw [hi]; exact dist_step_le (g.index (pathBond x y j).1, (pathBond x y j).2)
    · rw [← h₁, ← h₂, PathGeometry.dist_comm]
      rcases index_step g hg (pathBond x y j).1 (pathBond x y j).2 with hi | hi
      · rw [hi]; simp [siteDist]
      · rw [hi]; exact dist_step_le (g.index (pathBond x y j).1, (pathBond x y j).2)
  have h (j : ℕ) (hj : j ≤ l) :
      siteDist (g.index x) (g.index (pathVertex x y j)) ≤ j := by
    induction j with
    | zero => rw [vertex_zero]; simp [siteDist]
    | succ j ih =>
      have h₁ := ih (by omega)
      have h₂ : siteDist (g.index (pathVertex x y j))
          (g.index (pathVertex x y (j + 1))) ≤ 1 := hstep ⟨j, by omega⟩
      have h₃ := dist_triangle (g.index x) (g.index (pathVertex x y j))
        (g.index (pathVertex x y (j + 1)))
      exact h₃.trans (by omega)
  have hlast := h l le_rfl
  rw [show pathVertex x y l = y from vertex_end x y] at hlast
  exact hlast.trans_eq (path_length x y)

private theorem axis_cross (g : Grid) (hg : g.Legal) (y : ZMod g.coarse) :
    ∃ a : ZMod g.fine,
      (axisIndex g.L g.remainder a.val : ZMod g.coarse) = y ∧
      (axisIndex g.L g.remainder (a + 1).val : ZMod g.coarse) = y + 1 := by
  have hw : 0 < g.width y.val := by unfold Grid.width; have := hg.2.1; omega
  let k := g.width y.val - 1
  have hk : k < g.width y.val := by dsimp [k]; omega
  obtain ⟨ha, hi⟩ := axis_in_block g hg y k hk
  let a : ZMod g.fine := (axisStart g.L g.remainder y.val + k : ℕ)
  have hav : a.val = axisStart g.L g.remainder y.val + k := ZMod.val_natCast_of_lt ha
  have hb : a.val + 1 = axisStart g.L g.remainder (y.val + 1) := by
    rw [hav, start_succ]; dsimp [k]; omega
  refine ⟨a, ?_, ?_⟩
  · rw [hav, hi]; simp
  have hval : (a + 1).val = (a.val + 1) % g.fine := by
    rw [← ZMod.natCast_zmod_val a, ← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
    simp
  have hy := ZMod.val_lt y
  have hL : 0 < g.L := by have := hg.2.1; omega
  by_cases hend : y.val + 1 = g.coarse
  · have hz : (a + 1).val = 0 := by rw [hval, hb, hend, start_end g hg, Nat.mod_self]
    have hiz : axisIndex g.L g.remainder 0 = 0 := by unfold axisIndex; split <;> simp
    rw [hz, hiz, Nat.cast_zero, ← ZMod.natCast_zmod_val y, ← Nat.cast_one, ← Nat.cast_add,
      hend, ZMod.natCast_self]
  · have hh := start_strict (r := g.remainder) hL
      (show y.val + 1 < g.coarse by omega)
    rw [start_end g hg] at hh
    rw [hval, hb, Nat.mod_eq_of_lt hh,
      index_eq_of_interval hg le_rfl
        (start_strict hL (Nat.lt_succ_self (y.val + 1))), Nat.cast_add, Nat.cast_one]
    simp

private theorem axis_surj (g : Grid) (hg : g.Legal) (y : ZMod g.coarse) :
    ∃ a : ZMod g.fine, (axisIndex g.L g.remainder a.val : ZMod g.coarse) = y :=
  let ⟨a, h, _⟩ := axis_cross g hg y
  ⟨a, h⟩

theorem block_cross (g : Grid) (hg : g.Legal) (e : Bond g.coarse) :
    ∃ f : Bond g.fine, g.index f.1 = e.1 ∧ g.index f.tip = e.tip := by
  rcases e with ⟨Y, μ⟩
  fin_cases μ
  · obtain ⟨a, ha, ha'⟩ := axis_cross g hg Y.1
    obtain ⟨b, hb⟩ := axis_surj g hg Y.2
    refine ⟨((a,b), 0), Prod.ext ha hb, ?_⟩
    exact Prod.ext (by simpa [Bond.tip, Grid.index, step] using ha')
      (by simpa [Bond.tip, Grid.index, step] using hb)
  · obtain ⟨a, ha⟩ := axis_surj g hg Y.1
    obtain ⟨b, hb, hb'⟩ := axis_cross g hg Y.2
    refine ⟨((a,b), 1), Prod.ext ha hb, ?_⟩
    exact Prod.ext (by simpa [Bond.tip, Grid.index, step] using ha)
      (by simpa [Bond.tip, Grid.index, step] using hb')

end SigmaModel.CompactMargins
