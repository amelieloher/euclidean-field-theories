module

public import SigmaModel.Statements.Compact.Centres
public import SigmaModel.Proofs.Compact.LocalCentres.MatchConstruction

/-!
# Offsets in cut grids (P2:L887, L1078)



-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalCentres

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

theorem axisStart_succ (L r y : ℕ) :
    axisStart L r (y + 1) = axisStart L r y + L + if y < r then 1 else 0 := by
  unfold axisStart
  by_cases h : y < r
  · rw [ite_eq_left h, min_eq_left (by omega), min_eq_left (by omega)]
    ring
  · rw [ite_eq_right h, min_eq_right (by omega), min_eq_right (by omega)]
    ring

theorem axisStart_strict {L r : ℕ} (hL : 0 < L) :
    StrictMono (axisStart L r) := by
  intro a b hab
  unfold axisStart
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hab hL)
    (min_le_min_right _ hab.le)

theorem axisIndex_of_interval {L r y x : ℕ} (hL : 0 < L)
    (h₁ : axisStart L r y ≤ x) (h₂ : x < axisStart L r (y + 1)) :
    axisIndex L r x = y := by
  obtain ⟨ha, hb⟩ := axis_le (L := L) (r := r) (x := x) hL
  have hm := axisStart_strict (r := r) hL
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have hh := hm.monotone (show axisIndex L r x + 1 ≤ y by omega)
    omega
  · have hh := hm.monotone (show y + 1 ≤ axisIndex L r x by omega)
    omega

variable (g : Grid)

@[expose] def axisFineOffset (x : g.X) (i : Fin 2) : ℕ :=
  (axis x i).val - axisStart g.L g.remainder (axis (g.index x) i).val

private theorem index_axis_interval (hg : g.Legal) (x : g.X) (i : Fin 2) :
    axisStart g.L g.remainder (axis (g.index x) i).val ≤ (axis x i).val ∧
    (axis x i).val < axisStart g.L g.remainder ((axis (g.index x) i).val + 1) := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  fin_cases i
  · simp [axis, Grid.index]
    rw [Nat.mod_eq_of_lt (axis_lt hg (ZMod.val_lt x.1))]
    exact axis_le hL
  · simp [axis, Grid.index]
    rw [Nat.mod_eq_of_lt (axis_lt hg (ZMod.val_lt x.2))]
    exact axis_le hL

theorem axisFineOffset_lt (hg : g.Legal) (x : g.X) (i : Fin 2) :
    axisFineOffset g x i < g.width (axis (g.index x) i).val := by
  obtain ⟨h₁, h₂⟩ := index_axis_interval g hg x i
  rw [axisStart_succ] at h₂
  unfold axisFineOffset Grid.width
  omega

@[expose] def fineOfBlock (Y : g.Y) (a : Fin 2 → ℕ) : g.X :=
  ((axisStart g.L g.remainder Y.1.val + a 0 : ℕ),
   (axisStart g.L g.remainder Y.2.val + a 1 : ℕ))

private theorem axisStart_end (hg : g.Legal) :
    axisStart g.L g.remainder g.coarse = g.fine := by
  unfold axisStart
  rw [min_eq_right hg.2.2.2.2]
  have h := hg.2.2.1
  unfold Grid.remainder
  omega

theorem fineOfBlock_val (hg : g.Legal) (Y : g.Y) (a : Fin 2 → ℕ)
    (ha : ∀ i, a i < g.width (axis Y i).val) (i : Fin 2) :
    (axis (fineOfBlock g Y a) i).val =
      axisStart g.L g.remainder (axis Y i).val + a i := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hf := (axisStart_strict (r := g.remainder) hL).monotone
    (show (axis Y i).val + 1 ≤ g.coarse by have := ZMod.val_lt (axis Y i); omega)
  rw [axisStart_end g hg, axisStart_succ] at hf
  have hh := ha i
  unfold Grid.width at hh
  have h : axisStart g.L g.remainder (axis Y i).val + a i < g.fine := by omega
  fin_cases i <;> exact ZMod.val_natCast_of_lt h

theorem fineOfBlock_index (hg : g.Legal) (Y : g.Y) (a : Fin 2 → ℕ)
    (ha : ∀ i, a i < g.width (axis Y i).val) :
    g.index (fineOfBlock g Y a) = Y := by
  have h (i : Fin 2) : axisIndex g.L g.remainder
      (axis (fineOfBlock g Y a) i).val = (axis Y i).val := by
    rw [fineOfBlock_val g hg Y a ha i]
    apply axisIndex_of_interval (by have := hg.2.1; omega) (by omega)
    rw [axisStart_succ]
    have := ha i
    unfold Grid.width at this
    omega
  apply Prod.ext
  · unfold Grid.index
    rw [← axis_zero (fineOfBlock g Y a), h 0, axis_zero, ZMod.natCast_zmod_val]
  · unfold Grid.index
    rw [← axis_one (fineOfBlock g Y a), h 1, axis_one, ZMod.natCast_zmod_val]

theorem fineOfBlock_offset (hg : g.Legal) (Y : g.Y) (a : Fin 2 → ℕ)
    (ha : ∀ i, a i < g.width (axis Y i).val) (i : Fin 2) :
    axisFineOffset g (fineOfBlock g Y a) i = a i := by
  unfold axisFineOffset
  rw [fineOfBlock_index g hg Y a ha, fineOfBlock_val g hg Y a ha i]
  omega

theorem fineOfBlock_original (hg : g.Legal) (x : g.X) :
    fineOfBlock g (g.index x) (axisFineOffset g x) = x := by
  have h (i : Fin 2) := index_axis_interval g hg x i
  have he (i : Fin 2) : (axis (fineOfBlock g (g.index x) (axisFineOffset g x)) i).val =
      (axis x i).val := by
    rw [fineOfBlock_val g hg _ _ (axisFineOffset_lt g hg x)]
    unfold axisFineOffset
    have := (h i).1
    omega
  exact Prod.ext (ZMod.val_injective _ (he 0)) (ZMod.val_injective _ (he 1))

end SigmaModel.CompactLocalCentres
