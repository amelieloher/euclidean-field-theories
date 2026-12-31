module

public import SigmaModel.Defs.Stiff.Comparison
public import SigmaModel.Statements.Pred.Incoming
import SigmaModel.Proofs.Compact.GridFacts.Intervals
import SigmaModel.Proofs.Pred.Distance.CutGeometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Block positions on a repeated cut grid, for `GridPredictionComparison`
P2:L2912–2917, L2918–2920, L2930: the lifted lower-left corners of the blocks, their widths,
the number of long intervals between two blocks, and the distance of long intervals from the
cuts. -/

public section

namespace SigmaModel.GridPredictionComparison

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff CompactGridFacts

/-- The number of long intervals before the block `m` (negative for negative `m`). -/
@[expose] def longCount (g : Grid) (m : ℤ) : ℤ :=
  (m / (g.coarse : ℤ)) * g.remainder + min (m % (g.coarse : ℤ)) g.remainder

/-- The first site of the block `m` on the repeated axis. -/
@[expose] def start (g : Grid) (m : ℤ) : ℤ := g.L * m + longCount g m

/-- The width of the block `m` on the repeated axis. -/
@[expose] def wid (g : Grid) (m : ℤ) : ℕ := g.width (m % (g.coarse : ℤ)).toNat

theorem coarse_pos' (g : Grid) : (0 : ℤ) < g.coarse := by
  exact_mod_cast NeZero.pos g.coarse

private theorem side_eq (g : Grid) (hg : g.Legal) :
    (g.fine : ℤ) = (g.L : ℤ) * g.coarse + g.remainder := by
  have h := Nat.add_sub_of_le hg.2.2.1
  exact_mod_cast h.symm

theorem blockStart_apply (g : Grid) (hg : g.Legal) (Y : Lattice) (j : Fin 2) :
    blockStart g Y j = start g (Y j) := by
  have hc := coarse_pos' g
  have ht : ((Y j % (g.coarse : ℤ)).toNat : ℤ) = Y j % (g.coarse : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hc.ne')
  have hy := Int.mul_ediv_add_emod (Y j) (g.coarse : ℤ)
  simp only [blockStart, start, longCount, axisStart, Nat.cast_add, Nat.cast_mul,
    Nat.cast_min, ht, side_eq g hg]
  linear_combination (g.L : ℤ) * hy

theorem wid_eq (g : Grid) (m : ℤ) :
    wid g m = g.L + if m % (g.coarse : ℤ) < g.remainder then 1 else 0 := by
  have ht : ((m % (g.coarse : ℤ)).toNat : ℤ) = m % (g.coarse : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (coarse_pos' g).ne')
  unfold wid Grid.width
  congr 1
  by_cases h : m % (g.coarse : ℤ) < g.remainder
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem le_wid (g : Grid) (m : ℤ) : g.L ≤ wid g m := by
  rw [wid_eq]; omega

theorem wid_le (g : Grid) (m : ℤ) : wid g m ≤ g.L + 1 := by
  rw [wid_eq]; split <;> omega

private theorem longCount_succ (g : Grid) (hg : g.Legal) (m : ℤ) :
    longCount g (m + 1) =
      longCount g m + if m % (g.coarse : ℤ) < g.remainder then 1 else 0 := by
  have hc := coarse_pos' g
  have hr : (g.remainder : ℤ) ≤ g.coarse := by exact_mod_cast hg.2.2.2.2
  have h0 := Int.emod_nonneg m hc.ne'
  have h1 := Int.emod_lt_of_pos m hc
  have hm := Int.mul_ediv_add_emod m (g.coarse : ℤ)
  by_cases h : m % (g.coarse : ℤ) + 1 < g.coarse
  · have he : (m + 1) / (g.coarse : ℤ) = m / g.coarse ∧
        (m + 1) % (g.coarse : ℤ) = m % g.coarse + 1 :=
      (Int.ediv_emod_unique hc).2 ⟨by omega, by omega, h⟩
    unfold longCount
    rw [he.1, he.2]
    split <;> omega
  · have he : (m + 1) / (g.coarse : ℤ) = m / g.coarse + 1 ∧
        (m + 1) % (g.coarse : ℤ) = 0 :=
      (Int.ediv_emod_unique hc).2
        ⟨by rw [mul_add, mul_one]; omega, le_rfl, hc⟩
    unfold longCount
    rw [he.1, he.2, add_mul, one_mul]
    generalize m / (g.coarse : ℤ) * (g.remainder : ℤ) = p
    split <;> omega

theorem start_add_one (g : Grid) (hg : g.Legal) (m : ℤ) :
    start g (m + 1) = start g m + wid g m := by
  unfold start
  rw [longCount_succ g hg, wid_eq]
  push_cast
  ring

private theorem longCount_add (g : Grid) (hg : g.Legal) (m : ℤ) (k : ℕ) :
    longCount g m ≤ longCount g (m + k) ∧ longCount g (m + k) ≤ longCount g m + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + ((k + 1 : ℕ) : ℤ) = m + k + 1 by push_cast; ring, longCount_succ g hg]
    push_cast
    split <;> omega

theorem longCount_dist (g : Grid) (hg : g.Legal) (m n : ℤ) :
    |longCount g m - longCount g n| ≤ |m - n| := by
  rcases le_total n m with h | h
  · obtain ⟨k, hk⟩ := Int.le.dest h
    have := longCount_add g hg n k
    rw [hk] at this
    rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
    omega
  · obtain ⟨k, hk⟩ := Int.le.dest h
    have := longCount_add g hg m k
    rw [hk] at this
    rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
    omega

private theorem longCount_const (g : Grid) (hg : g.Legal) (m : ℤ) (k : ℕ)
    (h : ∀ n, m ≤ n → n ≤ m + k → ¬ n % (g.coarse : ℤ) < g.remainder) :
    longCount g (m + k) = longCount g m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + ((k + 1 : ℕ) : ℤ) = m + k + 1 by push_cast; ring, longCount_succ g hg,
      ite_eq_right (h (m + k) (by omega) (by omega)), add_zero]
    exact ih (fun n h₁ h₂ => h n h₁ (by omega))

/-- Without a long interval between two blocks, their relative shift vanishes and both
are short. -/
theorem no_long (g : Grid) (hg : g.Legal) (m n : ℤ)
    (h : ∀ k, min m n ≤ k → k ≤ max m n → ¬ k % (g.coarse : ℤ) < g.remainder) :
    longCount g m = longCount g n ∧ wid g m = g.L := by
  constructor
  · rcases le_total n m with hh | hh
    · obtain ⟨k, hk⟩ := Int.le.dest hh
      rw [← hk]
      exact longCount_const g hg n k fun t h₁ h₂ => h t (by omega) (by omega)
    · obtain ⟨k, hk⟩ := Int.le.dest hh
      rw [← hk]
      exact (longCount_const g hg m k fun t h₁ h₂ => h t (by omega) (by omega)).symm
  · rw [wid_eq, ite_eq_right (h m (by omega) (by omega)), add_zero]

theorem start_strictMono (g : Grid) (hg : g.Legal) : StrictMono (start g) := by
  apply strictMono_int_of_lt_succ
  intro m
  rw [start_add_one g hg]
  have := le_wid g m
  have := hg.2.1
  omega

theorem liftAxis_mem (g : Grid) (hg : g.Legal) (x : ℤ) :
    start g (g.liftAxis x) ≤ x ∧ x < start g (g.liftAxis x) + wid g (g.liftAxis x) := by
  have hc := coarse_pos' g
  have hR : (0 : ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
  obtain ⟨u, hr⟩ : ∃ u : ℕ, (u : ℤ) = x % (g.fine : ℤ) :=
    ⟨(x % (g.fine : ℤ)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hR.ne')⟩
  have hu : u < g.fine := by
    have := Int.emod_lt_of_pos x hR
    omega
  have ht := axisIndex_lt hg hu
  have hi := axisIndex_interval (L := g.L) (r := g.remainder) (x := u)
    (by have := hg.2.1; omega)
  rw [start_succ] at hi
  have hl : g.liftAxis x =
      (x / (g.fine : ℤ)) * g.coarse + (axisIndex g.L g.remainder u : ℤ) := by
    unfold Grid.liftAxis
    rw [show (x % (g.fine : ℤ)).toNat = u by omega]
  generalize axisIndex g.L g.remainder u = t at ht hi hl
  have he : (g.liftAxis x) / (g.coarse : ℤ) = x / g.fine ∧
      (g.liftAxis x) % (g.coarse : ℤ) = t :=
    (Int.ediv_emod_unique hc).2
      ⟨by rw [hl]; ring, by positivity, by exact_mod_cast ht⟩
  have hs : start g (g.liftAxis x) =
      (x / (g.fine : ℤ)) * g.fine + axisStart g.L g.remainder t := by
    have hd := Int.mul_ediv_add_emod (g.liftAxis x) (g.coarse : ℤ)
    rw [he.1, he.2] at hd
    unfold start longCount axisStart
    rw [he.1, he.2, ← hd, side_eq g hg]
    push_cast
    ring
  have hw : wid g (g.liftAxis x) = g.width t := by
    unfold wid
    rw [he.2, Int.toNat_natCast]
  have hx := Int.ediv_mul_add_emod x (g.fine : ℤ)
  rw [← hr] at hx
  rw [hs, hw]
  omega

theorem liftAxis_eq (g : Grid) (hg : g.Legal) (x m : ℤ) (h₁ : start g m ≤ x)
    (h₂ : x < start g m + wid g m) : g.liftAxis x = m := by
  have h := liftAxis_mem g hg x
  have hs := start_strictMono g hg
  rw [← start_add_one g hg] at h₂ h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl | hl
  · have := hs.monotone (show g.liftAxis x + 1 ≤ m by omega)
    omega
  · have := hs.monotone (show m + 1 ≤ g.liftAxis x by omega)
    omega

/-- The regular grid: equal intervals starting at multiples of the width. -/
theorem start_regular (g : Grid) (h : g.remainder = 0) (m : ℤ) :
    start g m = g.L * m ∧ wid g m = g.L := by
  have h0 := Int.emod_nonneg m (coarse_pos' g).ne'
  constructor
  · simp [start, longCount, h, h0]
  · rw [wid_eq, h, Nat.cast_zero, ite_eq_right (not_lt.2 h0), add_zero]

theorem liftAxis_regular (g : Grid) (hg : g.Legal) (h : g.remainder = 0) (x : ℤ) :
    g.liftAxis x = x / (g.L : ℤ) := by
  have hL : (0 : ℤ) < g.L := by have := hg.2.1; omega
  obtain ⟨h₁, h₂⟩ := start_regular g h (x / (g.L : ℤ))
  apply liftAxis_eq g hg
  · rw [h₁]
    exact Int.mul_ediv_self_le hL.ne'
  · rw [h₁, h₂]
    have := Int.lt_ediv_add_one_mul_self x hL
    linarith

private theorem circular_le {c : ℤ} (hc : 0 < c) (y q : ℤ) :
    min (y % c) (c - y % c) ≤ |y - q * c| := by
  have h0 := Int.emod_nonneg y hc.ne'
  have h1 := Int.emod_lt_of_pos y hc
  have hy := Int.ediv_mul_add_emod y c
  have he : y - q * c = (y / c - q) * c + y % c := by linear_combination -hy
  rw [he]
  rcases le_or_gt q (y / c) with h | h
  · have := mul_nonneg (show 0 ≤ y / c - q by omega) hc.le
    rw [abs_of_nonneg (by omega)]
    omega
  · have := mul_le_mul_of_nonneg_right (show y / c - q ≤ -1 by omega) hc.le
    rw [abs_of_nonpos (by omega)]
    omega

/-- A long interval between the blocks `X` and `Y` forces `Y` within the distance of `X`
plus one width of a cut. -/
theorem cut_of_long (g : Grid) (hg : g.Legal) (X Y : Lattice) (j : Fin 2) (n : ℤ)
    (h₁ : min (X j) (Y j) ≤ n) (h₂ : n ≤ max (X j) (Y j))
    (hn : n % (g.coarse : ℤ) < g.remainder) :
    (cutDistance ((Periods.square g.coarse g.coarse).proj Y) : ℤ) ≤
      |X j - Y j| + g.L := by
  have hc := coarse_pos' g
  have hr : (g.remainder : ℤ) < g.L := by exact_mod_cast hg.2.2.2.1
  have hv : (((Y j : ZMod g.coarse)).val : ℤ) = Y j % (g.coarse : ℤ) :=
    ZMod.val_intCast _
  have hcut : (cutDistance ((Periods.square g.coarse g.coarse).proj Y) : ℤ) ≤
      min (Y j % (g.coarse : ℤ)) (g.coarse - Y j % (g.coarse : ℤ)) := by
    have hlt := ZMod.val_lt (Y j : ZMod g.coarse)
    have hp : (Periods.square g.coarse g.coarse).proj Y =
        ((Y 0 : ZMod g.coarse), (Y 1 : ZMod g.coarse)) := rfl
    rw [SigmaModel.Pred.Distance.cutDistance_val, hp, ← hv]
    fin_cases j
    · simp only [Fin.zero_eta] at hlt ⊢
      omega
    · simp only [Fin.mk_one] at hlt ⊢
      omega
  have h := circular_le hc (Y j) (n / (g.coarse : ℤ))
  have hn' := Int.ediv_mul_add_emod n (g.coarse : ℤ)
  have h0 := Int.emod_nonneg n hc.ne'
  have hd : |Y j - n| ≤ |X j - Y j| := by
    rcases le_total (X j) (Y j) with hh | hh
    · rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)]
      omega
    · rw [abs_of_nonpos (by omega), abs_of_nonneg (by omega)]
      omega
  have ht : |Y j - n / (g.coarse : ℤ) * g.coarse| ≤ |Y j - n| + n % (g.coarse : ℤ) := by
    have he : Y j - n / (g.coarse : ℤ) * g.coarse = (Y j - n) + n % (g.coarse : ℤ) := by
      linear_combination -hn'
    rw [he]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg h0])
  omega

end SigmaModel.GridPredictionComparison
