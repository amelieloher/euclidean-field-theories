module

public import SigmaModel.Defs.Cal.Averages
public import SigmaModel.Defs.Spins

/-!
# The blocks of the reference tori, P2:L4819–4825
On the reference side there is no remainder, so the descendants of a site of level `i` at level zero
are a square of side `L^i`.
-/

public section

namespace SigmaModel.CalMeanNorm

open Compact Cal

theorem sideAt_true (s : Schedule) (i : ℕ) :
    s.sideAt true i = referenceTerminal s.mesh s.R s.J s.L * s.L ^ (s.J - i) := rfl

/-- The side at level zero is the side of the level times `L^i`. -/
theorem sideAt_zero (s : Schedule) {i : ℕ} (hi : i ≤ s.J) :
    s.sideAt true 0 = s.sideAt true i * s.L ^ i := by
  rw [sideAt_true, sideAt_true, mul_assoc, ← pow_add, Nat.sub_add_cancel hi, Nat.sub_zero]

private theorem axisIndex_zero (L a : ℕ) : axisIndex L 0 a = a / L := by
  simp [axisIndex]

private theorem remainder_zero (s : Schedule) {l : ℕ} (hl : l < s.J) :
    s.sideAt true l - s.L * s.sideAt true (l + 1) = 0 := by
  rw [sideAt_true, sideAt_true, show s.J - l = s.J - (l + 1) + 1 by omega, pow_succ]
  exact Nat.sub_eq_zero_of_le (le_of_eq (by ring))

private theorem fold_reference (s : Schedule) (a b m : ℕ) (hm : m ≤ s.J) :
    (List.range m).foldl (fun a k =>
      let l := 0 + k
      let r := s.sideAt true l - s.L * s.sideAt true (l + 1)
      (axisIndex s.L r a.1, axisIndex s.L r a.2)) (a, b) = (a / s.L ^ m, b / s.L ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add,
      remainder_zero s (show m < s.J by omega), axisIndex_zero]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]

/-- One coordinate: the fine points whose quotient is `y` form an interval of length `d`. -/
private theorem coordinate_iff {R c d : ℕ} [NeZero R] [NeZero c] (hR : R = c * d) (hd : 0 < d)
    (z : ZMod R) (y : ZMod c) :
    ((z.val / d : ℕ) : ZMod c) = y ↔ ∃ k < d, ((d * y.val : ℕ) : ZMod R) + (k : ZMod R) = z := by
  have hz : z.val / d < c := (Nat.div_lt_iff_lt_mul hd).mpr (hR ▸ z.val_lt)
  constructor
  · intro h
    have hy : y.val = z.val / d := by rw [← h, ZMod.val_cast_of_lt hz]
    refine ⟨z.val % d, Nat.mod_lt _ hd, ?_⟩
    rw [← Nat.cast_add, hy, Nat.div_add_mod, ZMod.natCast_zmod_val]
  · rintro ⟨k, hk, h⟩
    have hlt : d * y.val + k < R := by
      have h1 : d * (y.val + 1) ≤ d * c := Nat.mul_le_mul_left d y.val_lt
      rw [hR, mul_comm c d]
      rw [mul_add, mul_one] at h1
      omega
    have hv : z.val = d * y.val + k := by
      rw [← h, ← Nat.cast_add, ZMod.val_cast_of_lt hlt]
    rw [hv, Nat.mul_add_div hd, Nat.div_eq_of_lt hk, add_zero, ZMod.natCast_zmod_val]

/-- The descendants at level zero of a site of level `i` form the square of side `L^i`. -/
theorem descendants_eq_square (s : Schedule) (hs : s.Valid) (i : Fin (s.J + 1))
    (x : s.LevelSite true i) :
    descendants s hs true 0 i {x} =
      square (t := s.sideAt true ((0 : Fin (s.J + 1)) : ℕ))
        (w := s.sideAt true ((0 : Fin (s.J + 1)) : ℕ))
        (((((s.L ^ i.val : ℕ) : ℤ) * (x.1.val : ℤ) : ℤ) : ZMod _),
          ((((s.L ^ i.val : ℕ) : ℤ) * (x.2.val : ℤ) : ℤ) : ZMod _)) (s.L ^ i.val) := by
  have hi : i.val ≤ s.J := Nat.lt_succ_iff.mp i.isLt
  let _ := s.levelNeZero hs true i
  let _ : NeZero (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) := s.levelNeZero hs true 0
  have hd : 0 < s.L ^ i.val := by
    have : 2 ≤ s.L := hs.2.1
    positivity
  have hR : s.sideAt true ((0 : Fin (s.J + 1)) : ℕ) = s.sideAt true i.val * s.L ^ i.val :=
    sideAt_zero s hi
  ext z
  have h0 : ((0 : Fin (s.J + 1)) : ℕ) = 0 := rfl
  have ha : Cal.ancestor s true 0 i z =
      (((z.1.val / s.L ^ i.val : ℕ) : ZMod (s.sideAt true i.val)),
        ((z.2.val / s.L ^ i.val : ℕ) : ZMod (s.sideAt true i.val))) := by
    unfold Cal.ancestor
    simp only [h0, Nat.sub_zero]
    rw [fold_reference s _ _ _ hi]
  simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    square, Finset.mem_image, Finset.mem_product, Finset.mem_range, ha, Prod.ext_iff,
    coordinate_iff hR hd, Prod.fst_add, Prod.snd_add, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul]
  constructor
  · rintro ⟨⟨k, hk, h1⟩, l, hl, h2⟩
    exact ⟨(k, l), ⟨hk, hl⟩, h1, h2⟩
  · rintro ⟨⟨k, l⟩, ⟨hk, hl⟩, h1, h2⟩
    exact ⟨⟨k, hk, h1⟩, l, hl, h2⟩

end SigmaModel.CalMeanNorm
