module

public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pieces of two rings around a rectangle (towards `GapRingEntropyStep`)

P2:L5848–5851 and L6048–6050, in integer coordinates relative to the rectangle
`[0, W) × [0, H)`. Two rings of width `k` at radii `r/8` and `r - r/8` are cut into side pieces of
length at most `lam` and eight corner pieces. A side piece has a free block of normal width `3k`
and reads two outer strips at normal distance `k`. A corner piece reads nothing.
-/

public section

namespace SigmaModel.GapRingEntropyStep

/-- The product of two integer intervals. -/
@[expose] def box (x0 x1 y0 y1 : ℤ) : Finset (ℤ × ℤ) := Finset.Ico x0 x1 ×ˢ Finset.Ico y0 y1

theorem mem_box {x0 x1 y0 y1 : ℤ} {p : ℤ × ℤ} :
    p ∈ box x0 x1 y0 y1 ↔ (x0 ≤ p.1 ∧ p.1 < x1) ∧ (y0 ≤ p.2 ∧ p.2 < y1) := by
  simp [box, Finset.mem_product, Finset.mem_Ico]

/-- The data: the two sides of the rectangle, the radius, the width and the piece length. -/
structure Shape where
  W : ℤ
  H : ℤ
  r : ℤ
  k : ℤ
  lam : ℕ

/-- Size conditions on the shape. -/
structure Shape.Good (g : Shape) : Prop where
  W_pos : 0 < g.W
  H_pos : 0 < g.H
  k_pos : 1 ≤ g.k
  k_le : 400 * g.k ≤ g.r
  lam_pos : 1 ≤ g.lam

namespace Shape

variable (g : Shape)

/-- The radius of the inner (`false`) and outer (`true`) ring. -/
@[expose] def rad (ρ : Bool) : ℤ := bif ρ then g.r - g.r / 8 else g.r / 8

/-- The rectangle expanded by `t`. -/
@[expose] def expBox (t : ℤ) : Finset (ℤ × ℤ) := box (-t) (g.W + t) (-t) (g.H + t)

/-- The ring of width `k` at radius `rad ρ`. -/
@[expose] def ringBox (ρ : Bool) : Finset (ℤ × ℤ) :=
  g.expBox (g.rad ρ + g.k - 1) \ g.expBox (g.rad ρ - 1)

/-- The first tangential coordinate of the side pieces. -/
@[expose] def tlo (ρ : Bool) : ℤ := -g.rad ρ + 1 + 3 * g.k

/-- The end of the tangential range; `axis = true` is a side parallel to the first axis. -/
@[expose] def thi (ρ axis : Bool) : ℤ :=
  (bif axis then g.W else g.H) + g.rad ρ - 1 - 3 * g.k

/-- The number of pieces on a side. -/
@[expose] def count (ρ axis : Bool) : ℕ := ((g.thi ρ axis - g.tlo ρ).toNat + g.lam - 1) / g.lam

/-- The pieces: side pieces indexed by ring, axis, side and position, and the corners. -/
abbrev Index : Type :=
  (Σ σ : Bool × Bool × Bool, Fin (g.count σ.1 σ.2.1)) ⊕ (Bool × Bool × Bool)

/-- The start of the `i`-th piece. -/
@[expose] def a0 (ρ : Bool) (i : ℕ) : ℤ := g.tlo ρ + i * g.lam

/-- The end of the `i`-th piece. -/
@[expose] def a1 (ρ axis : Bool) (i : ℕ) : ℤ := min (g.a0 ρ i + g.lam) (g.thi ρ axis)

/-- The first normal coordinate of the ring on a side. -/
@[expose] def n0 (ρ axis high : Bool) : ℤ :=
  bif high then (bif axis then g.H else g.W) + g.rad ρ - 1 else -g.rad ρ - g.k + 1

/-- A box in tangential and normal coordinates. -/
@[expose] def sbox (axis : Bool) (t0 t1 m0 m1 : ℤ) : Finset (ℤ × ℤ) :=
  bif axis then box t0 t1 m0 m1 else box m0 m1 t0 t1

/-- The first coordinate of a corner block. -/
@[expose] def corner (L : ℤ) (ρ high : Bool) : ℤ :=
  bif high then L + g.rad ρ - 1 - 3 * g.k else -g.rad ρ - 2 * g.k + 1

/-- The free block of a piece. -/
@[expose] def blockZ : g.Index → Finset (ℤ × ℤ)
  | .inl ⟨σ, i⟩ => sbox σ.2.1 (g.a0 σ.1 i) (g.a1 σ.1 σ.2.1 i)
      (g.n0 σ.1 σ.2.1 σ.2.2 - g.k) (g.n0 σ.1 σ.2.1 σ.2.2 + 2 * g.k)
  | .inr σ => box (g.corner g.W σ.1 σ.2.1) (g.corner g.W σ.1 σ.2.1 + 5 * g.k)
      (g.corner g.H σ.1 σ.2.2) (g.corner g.H σ.1 σ.2.2 + 5 * g.k)

/-- The sites of the rings in a piece. -/
@[expose] def ringZ : g.Index → Finset (ℤ × ℤ)
  | .inl ⟨σ, i⟩ => sbox σ.2.1 (g.a0 σ.1 i) (g.a1 σ.1 σ.2.1 i)
      (g.n0 σ.1 σ.2.1 σ.2.2) (g.n0 σ.1 σ.2.1 σ.2.2 + g.k)
  | .inr σ => g.blockZ (.inr σ) ∩ g.ringBox σ.1

/-- The sites read by a piece. -/
@[expose] def readZ : g.Index → Finset (ℤ × ℤ)
  | .inl ⟨σ, i⟩ => sbox σ.2.1 (g.a0 σ.1 i) (g.a1 σ.1 σ.2.1 i)
        (g.n0 σ.1 σ.2.1 σ.2.2 - 2 * g.k) (g.n0 σ.1 σ.2.1 σ.2.2 - g.k) ∪
      sbox σ.2.1 (g.a0 σ.1 i) (g.a1 σ.1 σ.2.1 i)
        (g.n0 σ.1 σ.2.1 σ.2.2 + 2 * g.k) (g.n0 σ.1 σ.2.1 σ.2.2 + 3 * g.k)
  | .inr _ => ∅

/-- The window of a piece: `(x0, x1, y0, y1)`. -/
@[expose] def window : g.Index → ℤ × ℤ × ℤ × ℤ
  | .inl ⟨σ, i⟩ =>
      let t0 := g.a0 σ.1 i
      let t1 := g.a1 σ.1 σ.2.1 i
      let m0 := g.n0 σ.1 σ.2.1 σ.2.2 - 2 * g.k
      let m1 := g.n0 σ.1 σ.2.1 σ.2.2 + 3 * g.k
      bif σ.2.1 then (t0, t1, m0, m1) else (m0, m1, t0, t1)
  | .inr σ => (g.corner g.W σ.1 σ.2.1, g.corner g.W σ.1 σ.2.1 + 5 * g.k,
      g.corner g.H σ.1 σ.2.2, g.corner g.H σ.1 σ.2.2 + 5 * g.k)

/-- The window as a set. -/
@[expose] def winZ (p : g.Index) : Finset (ℤ × ℤ) :=
  box (g.window p).1 (g.window p).2.1 (g.window p).2.2.1 (g.window p).2.2.2

variable {g}

theorem mem_sbox {axis : Bool} {t0 t1 m0 m1 : ℤ} {p : ℤ × ℤ} :
    p ∈ sbox axis t0 t1 m0 m1 ↔
      (t0 ≤ (bif axis then p.1 else p.2) ∧ (bif axis then p.1 else p.2) < t1) ∧
        (m0 ≤ (bif axis then p.2 else p.1) ∧ (bif axis then p.2 else p.1) < m1) := by
  cases axis <;> simp [sbox, mem_box, and_comm]

theorem mem_expBox {t : ℤ} {p : ℤ × ℤ} :
    p ∈ g.expBox t ↔ (-t ≤ p.1 ∧ p.1 < g.W + t) ∧ (-t ≤ p.2 ∧ p.2 < g.H + t) := mem_box

theorem mem_ringBox {ρ : Bool} {p : ℤ × ℤ} :
    p ∈ g.ringBox ρ ↔ p ∈ g.expBox (g.rad ρ + g.k - 1) ∧ p ∉ g.expBox (g.rad ρ - 1) :=
  Finset.mem_sdiff

/-- The arithmetic facts about a position on a side. -/
theorem side_bounds (hg : g.Good) (ρ axis : Bool) (i : Fin (g.count ρ axis)) :
    g.tlo ρ ≤ g.a0 ρ i ∧ g.a0 ρ i < g.a1 ρ axis i ∧ g.a1 ρ axis i ≤ g.thi ρ axis ∧
      g.a1 ρ axis i ≤ g.a0 ρ i + g.lam := by
  have hl := hg.lam_pos
  have hi := i.2
  unfold count at hi
  have h1 : (i.1 + 1) * g.lam ≤ (g.thi ρ axis - g.tlo ρ).toNat + g.lam - 1 :=
    (Nat.le_div_iff_mul_le (by omega)).mp hi
  have h2 : i.1 * g.lam < (g.thi ρ axis - g.tlo ρ).toNat := by
    rw [add_mul, one_mul] at h1
    omega
  have h3 : ((i.1 * g.lam : ℕ) : ℤ) < ((g.thi ρ axis - g.tlo ρ).toNat : ℤ) := by
    exact_mod_cast h2
  rw [Nat.cast_mul] at h3
  have h4 : (0 : ℤ) ≤ (i.1 : ℤ) * (g.lam : ℤ) := by positivity
  unfold a1 a0
  refine ⟨by omega, ?_, min_le_right _ _, min_le_left _ _⟩
  exact lt_min (by omega) (by omega)

theorem a1_le_a0 {ρ axis : Bool} {i j : ℕ} (h : i < j) : g.a1 ρ axis i ≤ g.a0 ρ j := by
  refine (min_le_left _ _).trans ?_
  unfold a0
  have h1 : (((i + 1) * g.lam : ℕ) : ℤ) ≤ ((j * g.lam : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right g.lam h
  push_cast at h1
  rw [add_mul, one_mul] at h1
  omega

theorem ringZ_subset_blockZ (hg : g.Good) (p : g.Index) : g.ringZ p ⊆ g.blockZ p := by
  have := hg.k_pos
  rcases p with ⟨σ, i⟩ | σ
  · intro x hx
    simp only [ringZ, blockZ, mem_sbox] at hx ⊢
    omega
  · exact Finset.inter_subset_left

theorem blockZ_subset_winZ (hg : g.Good) (p : g.Index) : g.blockZ p ⊆ g.winZ p := by
  have := hg.k_pos
  rcases p with ⟨⟨ρ, axis, high⟩, i⟩ | σ
  · intro x hx
    cases axis <;>
      simp only [blockZ, winZ, window, mem_sbox, mem_box, Bool.cond_true,
        Bool.cond_false] at hx ⊢ <;>
      omega
  · exact Finset.Subset.refl _

theorem readZ_subset_winZ (hg : g.Good) (p : g.Index) : g.readZ p ⊆ g.winZ p := by
  have := hg.k_pos
  rcases p with ⟨⟨ρ, axis, high⟩, i⟩ | σ
  · intro x hx
    cases axis <;>
      simp only [readZ, winZ, window, Finset.mem_union, mem_sbox, mem_box, Bool.cond_true,
        Bool.cond_false] at hx ⊢ <;>
      omega
  · simp [readZ]

/-- Every window keeps a distance `r/40` from the rectangle and from the outside of
its expansion by `r`. -/
theorem window_bounds (hg : g.Good) (p : g.Index) :
    (g.window p).1 < (g.window p).2.1 ∧ (g.window p).2.2.1 < (g.window p).2.2.2 ∧
    -g.r ≤ (g.window p).1 - g.r / 40 ∧ (g.window p).2.1 + g.r / 40 ≤ g.W + g.r ∧
    -g.r ≤ (g.window p).2.2.1 - g.r / 40 ∧ (g.window p).2.2.2 + g.r / 40 ≤ g.H + g.r ∧
    ((g.window p).2.1 + g.r / 40 ≤ 0 ∨ g.W ≤ (g.window p).1 - g.r / 40 ∨
      (g.window p).2.2.2 + g.r / 40 ≤ 0 ∨ g.H ≤ (g.window p).2.2.1 - g.r / 40) := by
  have hk := hg.k_pos
  have hkr := hg.k_le
  have hW := hg.W_pos
  have hH := hg.H_pos
  rcases p with ⟨⟨ρ, axis, high⟩, i⟩ | ⟨ρ, hx, hy⟩
  · have h := side_bounds hg ρ axis i
    cases ρ <;> cases axis <;> cases high <;>
      simp only [window, n0, tlo, thi, rad, Bool.cond_true, Bool.cond_false] at h ⊢ <;> omega
  · cases ρ <;> cases hx <;> cases hy <;>
      simp only [window, corner, rad, Bool.cond_true, Bool.cond_false] <;> omega

theorem winZ_subset_expBox (hg : g.Good) (p : g.Index) : g.winZ p ⊆ g.expBox g.r := by
  intro x hx
  have := window_bounds hg p
  have := hg.k_le
  have := hg.k_pos
  rw [mem_expBox]
  rw [winZ, mem_box] at hx
  omega

theorem winZ_disjoint_expBox_zero (hg : g.Good) (p : g.Index) :
    Disjoint (g.winZ p) (g.expBox 0) := by
  rw [Finset.disjoint_left]
  intro x hx h0
  have := window_bounds hg p
  have := hg.k_le
  have := hg.k_pos
  rw [mem_expBox] at h0
  rw [winZ, mem_box] at hx
  omega

theorem ringZ_subset_ringBox (hg : g.Good) (p : g.Index) :
    g.ringZ p ⊆ g.ringBox (Sum.elim (fun s => s.1.1) (fun s => s.1) p) := by
  have hk := hg.k_pos
  have hkr := hg.k_le
  have hW := hg.W_pos
  have hH := hg.H_pos
  rcases p with ⟨⟨ρ, axis, high⟩, i⟩ | σ
  · intro x hx
    have h := side_bounds hg ρ axis i
    rw [Sum.elim_inl, mem_ringBox, mem_expBox, mem_expBox]
    cases ρ <;> cases axis <;> cases high <;>
      simp only [ringZ, mem_sbox, n0, tlo, thi, rad, Bool.cond_true,
        Bool.cond_false] at h hx ⊢ <;> omega
  · exact Finset.inter_subset_right

/-- A tangential coordinate in the range of a side lies in one of its pieces. -/
theorem exists_piece (hg : g.Good) (ρ axis : Bool) {t : ℤ} (h0 : g.tlo ρ ≤ t)
    (h1 : t < g.thi ρ axis) :
    ∃ i : Fin (g.count ρ axis), g.a0 ρ i ≤ t ∧ t < g.a1 ρ axis i := by
  have hl := hg.lam_pos
  set n := (t - g.tlo ρ).toNat with hn
  have hn' : (n : ℤ) = t - g.tlo ρ := by omega
  have h2 := Nat.div_mul_le_self n g.lam
  have hlt : n / g.lam < g.count ρ axis := by
    unfold count
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    change (n / g.lam + 1) * g.lam ≤ _
    rw [add_mul, one_mul]
    omega
  refine ⟨⟨_, hlt⟩, ?_, ?_⟩
  · unfold a0
    have h3 : ((n / g.lam * g.lam : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast h2
    rw [Nat.cast_mul] at h3
    change g.tlo ρ + ((n / g.lam : ℕ) : ℤ) * g.lam ≤ t
    omega
  · refine lt_min ?_ h1
    unfold a0
    have h4 := Nat.lt_div_mul_add (a := n) (b := g.lam) (by omega)
    have h3 : (n : ℤ) < ((n / g.lam * g.lam + g.lam : ℕ) : ℤ) := by exact_mod_cast h4
    rw [Nat.cast_add, Nat.cast_mul] at h3
    change t < g.tlo ρ + ((n / g.lam : ℕ) : ℤ) * g.lam + g.lam
    omega

/-- The pieces cover both rings. -/
theorem exists_ringZ (hg : g.Good) (ρ : Bool) {x : ℤ × ℤ} (hx : x ∈ g.ringBox ρ) :
    ∃ p : g.Index, x ∈ g.ringZ p := by
  have hk := hg.k_pos
  have hkr := hg.k_le
  have hW := hg.W_pos
  have hH := hg.H_pos
  have hrad : 30 * g.k ≤ g.rad ρ := by
    cases ρ <;> simp only [rad, Bool.cond_true, Bool.cond_false] <;> omega
  have hx' := mem_ringBox.mp hx
  rw [mem_expBox, mem_expBox] at hx'
  -- a horizontal or vertical side piece
  have side : ∀ (axis high : Bool), g.tlo ρ ≤ (bif axis then x.1 else x.2) →
      (bif axis then x.1 else x.2) < g.thi ρ axis →
      g.n0 ρ axis high ≤ (bif axis then x.2 else x.1) →
      (bif axis then x.2 else x.1) < g.n0 ρ axis high + g.k → ∃ p : g.Index, x ∈ g.ringZ p := by
    intro axis high h0 h1 h2 h3
    obtain ⟨i, hi0, hi1⟩ := exists_piece hg ρ axis h0 h1
    refine ⟨.inl ⟨(ρ, axis, high), i⟩, ?_⟩
    simp only [ringZ, mem_sbox]
    exact ⟨⟨hi0, hi1⟩, h2, h3⟩
  have crn : ∀ (hx1 hy1 : Bool), g.corner g.W ρ hx1 ≤ x.1 →
      x.1 < g.corner g.W ρ hx1 + 5 * g.k → g.corner g.H ρ hy1 ≤ x.2 →
      x.2 < g.corner g.H ρ hy1 + 5 * g.k → ∃ p : g.Index, x ∈ g.ringZ p := by
    intro hx1 hy1 h0 h1 h2 h3
    refine ⟨.inr (ρ, hx1, hy1), ?_⟩
    simp only [ringZ, blockZ, Finset.mem_inter, mem_box]
    exact ⟨⟨⟨h0, h1⟩, h2, h3⟩, hx⟩
  by_cases hxl : x.1 < g.tlo ρ
  · by_cases hyl : x.2 < g.tlo ρ
    · refine crn false false ?_ ?_ ?_ ?_ <;>
        simp only [corner, tlo, Bool.cond_false] at hxl hyl ⊢ <;> omega
    · by_cases hyh : g.thi ρ false ≤ x.2
      · refine crn false true ?_ ?_ ?_ ?_ <;>
          simp only [corner, tlo, thi, Bool.cond_false, Bool.cond_true] at hxl hyh ⊢ <;> omega
      · refine side false false (by simpa using not_lt.mp hyl) (by simpa using not_le.mp hyh)
          ?_ ?_ <;>
          simp only [n0, tlo, thi, Bool.cond_false] at hxl hyl hyh ⊢ <;> omega
  · by_cases hxh : g.thi ρ true ≤ x.1
    · by_cases hyl : x.2 < g.tlo ρ
      · refine crn true false ?_ ?_ ?_ ?_ <;>
          simp only [corner, tlo, thi, Bool.cond_false, Bool.cond_true] at hxh hyl ⊢ <;> omega
      · by_cases hyh : g.thi ρ false ≤ x.2
        · refine crn true true ?_ ?_ ?_ ?_ <;>
            simp only [corner, thi, Bool.cond_false, Bool.cond_true] at hxh hyh ⊢ <;> omega
        · refine side false true (by simpa using not_lt.mp hyl) (by simpa using not_le.mp hyh)
            ?_ ?_ <;>
            simp only [n0, tlo, thi, Bool.cond_false, Bool.cond_true] at hxh hyl hyh ⊢ <;> omega
    · have h0 := not_lt.mp hxl
      have h1 := not_le.mp hxh
      by_cases hylow : x.2 < -g.rad ρ + 1
      · refine side true false (by simpa using h0) (by simpa using h1) ?_ ?_ <;>
          simp only [n0, Bool.cond_false, Bool.cond_true] <;> omega
      · refine side true true (by simpa using h0) (by simpa using h1) ?_ ?_ <;>
          simp only [n0, tlo, thi, Bool.cond_true] at h0 h1 ⊢ <;> omega

end Shape

end SigmaModel.GapRingEntropyStep
