module

public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Bg.Lattice.Paths.ShellSum
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniform geometry for the force estimate (P2:L1029–1047)



-/

public section

namespace SigmaModel.CompactForce

open Compact Bg Bg.PathGeometry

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

private theorem axisStart_strict {L r : ℕ} (hL : 0 < L) :
    StrictMono (axisStart L r) := by
  intro a b hab
  unfold axisStart
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hab hL)
    (min_le_min_right _ hab.le)

private theorem axisIndex_step {g : Grid} (hg : g.Legal) (a : ZMod g.fine) :
    (axisIndex g.L g.remainder (a + 1).val : ZMod g.coarse) =
      (axisIndex g.L g.remainder a.val : ZMod g.coarse) ∨
    (axisIndex g.L g.remainder (a + 1).val : ZMod g.coarse) =
      (axisIndex g.L g.remainder a.val : ZMod g.coarse) + 1 := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hf : 1 < g.fine := by
    obtain ⟨hc, hl, hf, _, _⟩ := hg
    nlinarith
  have he : axisStart g.L g.remainder g.coarse = g.fine := by
    unfold axisStart
    rw [min_eq_right hg.2.2.2.2]
    unfold Grid.remainder
    have := hg.2.2.1
    omega
  have hval : (a + 1).val = (a.val + 1) % g.fine := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hf]
  let i := axisIndex g.L g.remainder a.val
  obtain ⟨hi₁, hi₂⟩ := axis_le (r := g.remainder) (x := a.val) hL
  have hic := axis_lt hg (ZMod.val_lt a)
  have hmono := axisStart_strict (r := g.remainder) hL
  by_cases h : a.val + 1 < g.fine
  · rw [hval, Nat.mod_eq_of_lt h]
    let j := axisIndex g.L g.remainder (a.val + 1)
    obtain ⟨hj₁, hj₂⟩ := axis_le (r := g.remainder) (x := a.val + 1) hL
    have hji : i ≤ j := by
      by_contra hn
      have hh := hmono (show j < i from by omega)
      have hh' := hmono.monotone (show j + 1 ≤ i from by omega)
      change axisStart g.L g.remainder i ≤ a.val at hi₁
      change a.val + 1 < axisStart g.L g.remainder (j + 1) at hj₂
      omega
    have hij : j ≤ i + 1 := by
      by_contra hn
      have hh := hmono (show i + 1 < j from by omega)
      change a.val < axisStart g.L g.remainder (i + 1) at hi₂
      change axisStart g.L g.remainder j ≤ a.val + 1 at hj₁
      omega
    change (j : ZMod g.coarse) = (i : ZMod g.coarse) ∨
      (j : ZMod g.coarse) = (i : ZMod g.coarse) + 1
    have hj' : j = i ∨ j = i + 1 := by omega
    rcases hj' with h' | h' <;> simp [h']
  · have ha := ZMod.val_lt a
    have hlast : a.val + 1 = g.fine := by omega
    have hi' : i + 1 = g.coarse := by
      by_contra hn
      have hh := hmono (show i + 1 < g.coarse from by omega)
      change a.val < axisStart g.L g.remainder (i + 1) at hi₂
      omega
    rw [hval, hlast, Nat.mod_self]
    have h0 : axisIndex g.L g.remainder 0 = 0 := by
      unfold axisIndex
      split <;> simp
    rw [h0, Nat.cast_zero]
    right
    change 0 = (i : ZMod g.coarse) + 1
    rw [← Nat.cast_one, ← Nat.cast_add, hi']
    simp

theorem index_step_le (g : Grid) (hg : g.Legal) (x : g.X) (μ : Fin 2) :
    siteDist (g.index x) (g.index (x + step g.fine g.fine μ)) ≤ 1 := by
  fin_cases μ
  · obtain h | h := axisIndex_step hg x.1
    · simp [Grid.index, step, h, siteDist]
    · have he : g.index (x + step g.fine g.fine 0) =
          g.index x + step g.coarse g.coarse 0 := by simp [Grid.index, step, h]
      change siteDist (g.index x) (g.index (x + step g.fine g.fine 0)) ≤ 1
      rw [he]
      exact dist_step_le (g.index x, 0)
  · obtain h | h := axisIndex_step hg x.2
    · simp [Grid.index, step, h, siteDist]
    · have he : g.index (x + step g.fine g.fine 1) =
          g.index x + step g.coarse g.coarse 1 := by simp [Grid.index, step, h]
      change siteDist (g.index x) (g.index (x + step g.fine g.fine 1)) ≤ 1
      rw [he]
      exact dist_step_le (g.index x, 1)

theorem path_lipschitz {R : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : Site R R → E) {a : ℝ}
    (hf : ∀ x μ, ‖f (x + step R R μ) - f x‖ ≤ a) (x y : Site R R) :
    ‖f y - f x‖ ≤ a * siteDist x y := by
  have hnorm := norm_sum_le Finset.univ (fun j => pathIncrement f x y j)
  rw [sum_pathIncrement] at hnorm
  refine hnorm.trans ?_
  calc
    _ ≤ ∑ _j : Fin (coordinatePath (centeredSite (y - x))).length, a := by
      apply Finset.sum_le_sum
      intro j hj
      unfold pathIncrement
      split <;> simp only [norm_neg] <;> exact hf _ _
    _ = _ := by simp [path_length, mul_comm, nsmul_eq_mul]

theorem index_dist_le (g : Grid) (hg : g.Legal) (x y : g.X) :
    siteDist (g.index x) (g.index y) ≤ siteDist x y := by
  let N := (coordinatePath (centeredSite (y - x))).length
  have h : ∀ k ≤ N, siteDist (g.index x) (g.index (pathVertex x y k)) ≤ k := by
    intro k
    induction k with
    | zero => simp [vertex_zero, siteDist]
    | succ k ih =>
      intro hk
      let j : Fin N := ⟨k, by omega⟩
      have hb := bond_vertices x y j
      have hstep : siteDist (g.index (pathVertex x y k))
          (g.index (pathVertex x y (k + 1))) ≤ 1 := by
        split at hb
        · rw [← hb.1, ← hb.2]
          exact index_step_le g hg _ _
        · rw [dist_comm, ← hb.1, ← hb.2]
          exact index_step_le g hg _ _
      apply (dist_triangle _ (g.index (pathVertex x y k)) _).trans
      have := ih (by omega)
      omega
  have hh := h N le_rfl
  dsimp [N] at hh
  rw [vertex_end, path_length] at hh
  exact hh

theorem radial_moment (c : ℝ) (hc : 0 < c) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, (1 + (siteDist x y : ℝ)) ^ k * Real.exp (-c * siteDist x y) ≤ B := by
  let f (r : ℕ) := (1 + (r : ℝ)) ^ k * Real.exp (-c * r)
  have hnon (r : ℕ) : 0 ≤ f r := by dsimp [f]; positivity
  have hs : Summable (fun r : ℕ => ((r : ℝ) + 1) * f r) := by
    let A := (Nat.factorial (k + 1) : ℝ) * (c / 2)⁻¹ ^ (k + 1) * Real.exp (c / 2)
    have hgeo : Summable (fun r : ℕ => A * Real.exp (-(c / 2) * r)) := by
      have h := summable_geometric_of_lt_one (Real.exp_nonneg (-c / 2))
        (Real.exp_lt_one_iff.mpr (by linarith : -c / 2 < 0))
      convert h.mul_left A using 1
      funext r
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    apply hgeo.of_nonneg_of_le (fun r => mul_nonneg (by positivity) (hnon r))
    intro r
    have h := Real.pow_div_factorial_le_exp ((c / 2) * (1 + (r : ℝ)))
      (by positivity) (k + 1)
    have h' : (1 + (r : ℝ)) ^ (k + 1) ≤
        (Nat.factorial (k + 1) : ℝ) * (c / 2)⁻¹ ^ (k + 1) *
          Real.exp ((c / 2) * (1 + (r : ℝ))) := by
      rw [mul_pow] at h
      have hp : 0 < (c / 2) ^ (k + 1) := by positivity
      have hh := (div_le_iff₀ (by positivity : 0 < (Nat.factorial (k + 1) : ℝ))).1 h
      rw [inv_pow]
      calc
        _ ≤ (Real.exp ((c / 2) * (1 + (r : ℝ))) * (Nat.factorial (k + 1) : ℝ)) /
            (c / 2) ^ (k + 1) := by
          apply (le_div_iff₀ hp).2
          simpa [mul_comm, mul_left_comm, mul_assoc] using hh
        _ = _ := by ring
    dsimp [f, A]
    rw [show (r : ℝ) + 1 = 1 + r by ring, ← mul_assoc, ← pow_succ' (1 + (r : ℝ)) k]
    calc
      _ ≤ _ * Real.exp (-c * r) := mul_le_mul_of_nonneg_right h' (Real.exp_nonneg _)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc _ (Real.exp (c / 2)) _, ← Real.exp_add]
        congr 2
        ring
  refine ⟨1 + 4 * ∑' r : ℕ, ((r : ℝ) + 1) * f r, ?_, ?_⟩
  · have h : 0 ≤ ∑' r : ℕ, ((r : ℝ) + 1) * f r :=
      tsum_nonneg (fun r => mul_nonneg (by positivity) (hnon r))
    linarith
  · intro R _ x
    have h := (Bg.TorusShellSum.proof R R x f hnon hs).2
    rw [tsum_fintype] at h
    exact h.trans (by linarith)

end SigmaModel.CompactForce

