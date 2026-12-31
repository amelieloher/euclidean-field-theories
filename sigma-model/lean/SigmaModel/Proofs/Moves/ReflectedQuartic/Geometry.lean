module

public import SigmaModel.Defs.Moves.Reflection
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! Geometry of the clamped reflected axes for CompactReflectedQuartic (P2:L1212–1221). -/

@[expose] public section

namespace SigmaModel.ReflectedQuartic

open Compact

variable {R : ℕ}

/-- The distance in input indices from the held endpoint, capped at level `l`. -/
def axisIndex (a : ZMod R) (m : ℕ) (shifted : Bool) (l : ℕ) (x : ZMod R) : ℕ :=
  let k := (x - doubleStart a m shifted).val
  min l (min k (2 * m - k))

def axisOffset (a : ZMod R) (m : ℕ) (shifted : Bool) (l : ℕ) (x : ZMod R) : ℕ :=
  if returnRight a m then axisIndex a m shifted l x else m - axisIndex a m shifted l x

def axisPoint (a : ZMod R) (m : ℕ) (shifted : Bool) (l : ℕ) (x : ZMod R) : ZMod R :=
  a + (axisOffset a m shifted l x : ZMod R)

theorem axisIndex_le (a : ZMod R) (m l : ℕ) (b : Bool) (x : ZMod R) :
    axisIndex a m b l x ≤ m := by
  unfold axisIndex
  dsimp only
  omega

theorem axisOffset_le (a : ZMod R) (m l : ℕ) (b : Bool) (x : ZMod R) :
    axisOffset a m b l x ≤ m := by
  unfold axisOffset
  split
  · exact axisIndex_le a m l b x
  · omega

theorem axisPoint_zero (a : ZMod R) (m : ℕ) (b : Bool) (x : ZMod R) :
    axisPoint a m b 0 x = held a m := by
  simp [axisPoint, axisOffset, axisIndex, held]
  split <;> simp_all

theorem axisPoint_full (a : ZMod R) (m : ℕ) (b : Bool) (x : ZMod R) :
    axisPoint a m b m x = reflectedAxis a m b x := by
  unfold axisPoint reflectedAxis axisOffset axisIndex
  dsimp only
  by_cases h : 2 * m < (x - doubleStart a m b).val
  · have hz : 2 * m - (x - doubleStart a m b).val = 0 := by omega
    simp [h, hz, held]
    split <;> simp_all
  · have hmin : min (x - doubleStart a m b).val
        (2 * m - (x - doubleStart a m b).val) ≤ m := by omega
    rw [min_eq_right hmin, ite_eq_right h]

private theorem val_step [NeZero R] (s x : ZMod R) (hR : 1 < R) :
    (x + 1 - s).val = ((x - s).val + 1) % R := by
  rw [show x + 1 - s = x - s + 1 by abel, ZMod.val_add,
    ← Nat.cast_one (R := ZMod R), ZMod.val_natCast_of_lt hR]

theorem axisOffset_step [NeZero R] (a : ZMod R) {m l : ℕ} (b : Bool) (x : ZMod R)
    (hR : 2 * m + 1 < R) :
    axisOffset a m b l (x + 1) ≤ axisOffset a m b l x + 1 ∧
    axisOffset a m b l x ≤ axisOffset a m b l (x + 1) + 1 := by
  have hk := ZMod.val_lt (x - doubleStart a m b)
  have he := val_step (doubleStart a m b) x (by omega)
  unfold axisOffset axisIndex
  dsimp only
  rw [he]
  by_cases h : (x - doubleStart a m b).val + 1 < R
  · rw [Nat.mod_eq_of_lt h]
    split <;> omega
  · have he' : ((x - doubleStart a m b).val + 1) % R = 0 := by
      rw [show (x - doubleStart a m b).val + 1 = R by omega, Nat.mod_self]
    rw [he']
    split <;> omega

theorem axisOffset_level (a : ZMod R) (m l : ℕ) (b : Bool) (x : ZMod R) :
    axisOffset a m b (l + 1) x ≤ axisOffset a m b l x + 1 ∧
    axisOffset a m b l x ≤ axisOffset a m b (l + 1) x + 1 := by
  unfold axisOffset axisIndex
  dsimp only
  split <;> omega

theorem axisPoint_exterior [NeZero R] (a : ZMod R) (m l : ℕ) (b : Bool) (x : ZMod R)
    (hx : 2 * m < (x - doubleStart a m b).valMinAbs.natAbs) :
    axisPoint a m b l x = held a m := by
  have hv : 2 * m < (x - doubleStart a m b).val := by
    rw [ZMod.valMinAbs_natAbs_eq_min] at hx
    omega
  have hz : 2 * m - (x - doubleStart a m b).val = 0 := by omega
  simp [axisPoint, axisOffset, axisIndex, held, hz]
  split <;> simp_all

variable {n : ℕ}

/-- Two independently clamped axes of a reflected configuration. -/
def field (q : Config (Site R R) n) (a : Site R R) (m : ℕ) (b₁ b₂ : Bool)
    (l k : ℕ) : Config (Site R R) n :=
  fun x => q (axisPoint a.1 m b₁ l x.1, axisPoint a.2 m b₂ k x.2)

theorem field_apply (q : Config (Site R R) n) (a : Site R R) (m : ℕ) (b₁ b₂ : Bool)
    (l k : ℕ) (x : Site R R) :
    field q a m b₁ b₂ l k x = q (axisPoint a.1 m b₁ l x.1, axisPoint a.2 m b₂ k x.2) := rfl

private def readSquare (q : Config (Site R R) n) (a : Site R R) (i j : ℕ) : Amb n :=
  q (a + ((i : ZMod R), (j : ZMod R)))

private theorem mem_square {a : Site R R} {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    a + ((i : ZMod R), (j : ZMod R)) ∈ square a (m + 1) := by
  unfold square
  exact Finset.mem_image.mpr ⟨(i,j), by simp [hi, hj], rfl⟩

/-- Chords of the input square, including its periodic lift. -/
structure SquareChords (q : Config (Site R R) n) (a : Site R R) (m : ℕ) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  bound : ∀ e : Bond R, e.1 ∈ square a (m + 1) → e.tip ∈ square a (m + 1) →
    chord q e ≤ w

private theorem read_horiz {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {w : ℝ}
    (h : SquareChords q a m w) {i j : ℕ} (hi : i + 1 ≤ m) (hj : j ≤ m) :
    ‖readSquare q a i j - readSquare q a (i + 1) j‖ ≤ w := by
  let e : Bond R := (a + ((i : ZMod R), (j : ZMod R)), 0)
  have he : e.tip = a + (((i + 1 : ℕ) : ZMod R), (j : ZMod R)) := by
    simp [e, Bond.tip, step, Nat.cast_add, Prod.mk_add_mk, add_assoc]
  have hb := h.bound e (mem_square (by omega) hj) (he ▸ mem_square hi hj)
  simpa only [chord, e, he, readSquare] using hb

private theorem read_vert {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {w : ℝ}
    (h : SquareChords q a m w) {i j : ℕ} (hi : i ≤ m) (hj : j + 1 ≤ m) :
    ‖readSquare q a i j - readSquare q a i (j + 1)‖ ≤ w := by
  let e : Bond R := (a + ((i : ZMod R), (j : ZMod R)), 1)
  have he : e.tip = a + ((i : ZMod R), ((j + 1 : ℕ) : ZMod R)) := by
    simp [e, Bond.tip, step, Nat.cast_add, Prod.mk_add_mk, add_assoc]
  have hb := h.bound e (mem_square hi (by omega)) (he ▸ mem_square hi hj)
  simpa only [chord, e, he, readSquare] using hb

private theorem read_horiz_close {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {w : ℝ}
    (h : SquareChords q a m w) {i i' j : ℕ}
    (hi : i ≤ m) (hi' : i' ≤ m) (hj : j ≤ m)
    (h₁ : i ≤ i' + 1) (h₂ : i' ≤ i + 1) :
    ‖readSquare q a i j - readSquare q a i' j‖ ≤ w := by
  have he : i = i' ∨ i + 1 = i' ∨ i' + 1 = i := by omega
  rcases he with rfl | rfl | he
  · simpa using h.nonneg
  · exact read_horiz h hi' hj
  · rw [← he, norm_sub_rev]
    exact read_horiz h (he ▸ hi) hj

private theorem read_vert_close {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {w : ℝ}
    (h : SquareChords q a m w) {i j j' : ℕ}
    (hi : i ≤ m) (hj : j ≤ m) (hj' : j' ≤ m)
    (h₁ : j ≤ j' + 1) (h₂ : j' ≤ j + 1) :
    ‖readSquare q a i j - readSquare q a i j'‖ ≤ w := by
  have he : j = j' ∨ j + 1 = j' ∨ j' + 1 = j := by omega
  rcases he with rfl | rfl | he
  · simpa using h.nonneg
  · exact read_vert h hi hj'
  · rw [← he, norm_sub_rev]
    exact read_vert h hi (he ▸ hj)

/-- Clamping never increases the maximum chord of the input square. -/
theorem field_chord [NeZero R] {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {w : ℝ}
    (h : SquareChords q a m w) (hR : 2 * m + 1 < R)
    (b₁ b₂ : Bool) (l k : ℕ) (e : Bond R) : chord (field q a m b₁ b₂ l k) e ≤ w := by
  rcases e with ⟨⟨x,y⟩, j⟩
  fin_cases j
  · have hs := axisOffset_step a.1 (l := l) b₁ x hR
    change ‖readSquare q a (axisOffset a.1 m b₁ l x) (axisOffset a.2 m b₂ k y) -
      readSquare q a (axisOffset a.1 m b₁ l (x + 1)) (axisOffset a.2 m b₂ k (y + 0))‖ ≤ w
    rw [add_zero]
    exact read_horiz_close h (axisOffset_le ..) (axisOffset_le ..) (axisOffset_le ..) hs.2 hs.1
  · have hs := axisOffset_step a.2 (l := k) b₂ y hR
    change ‖readSquare q a (axisOffset a.1 m b₁ l x) (axisOffset a.2 m b₂ k y) -
      readSquare q a (axisOffset a.1 m b₁ l (x + 0)) (axisOffset a.2 m b₂ k (y + 1))‖ ≤ w
    rw [add_zero]
    exact read_vert_close h (axisOffset_le ..) (axisOffset_le ..) (axisOffset_le ..) hs.2 hs.1

/-- Successive clamp levels move every spin by at most one input chord. -/
theorem field_level {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {w : ℝ}
    (h : SquareChords q a m w) (b₁ b₂ : Bool) (l k : ℕ) (x : Site R R) :
    ‖(field q a m b₁ b₂ (l + 1) k x : Amb n) - field q a m b₁ b₂ l k x‖ ≤ w := by
  have hs := axisOffset_level a.1 m l b₁ x.1
  exact read_horiz_close h (axisOffset_le ..) (axisOffset_le ..) (axisOffset_le ..) hs.1 hs.2

end SigmaModel.ReflectedQuartic

