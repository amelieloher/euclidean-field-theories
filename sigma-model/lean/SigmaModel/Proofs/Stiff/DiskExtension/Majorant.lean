module

public import SigmaModel.Proofs.Stiff.DiskExtension.Energy
public import SigmaModel.Proofs.Compact.MinimumMatch.BlockDistance

/-!
# The exponential majorant of the second derivative (P2:L2789–2796)

Every entry of the kernel of the energy is bounded by a constant times
`exp(-(2ρ/L) |x-y|)`: the block terms because a block has diameter `O(L)`.
-/

public section

namespace SigmaModel.CentreDiskExtension

open Compact Finset

theorem siteDist_self_eq {R : ℕ} (x : Site R R) : siteDist x x = 0 := by
  simp [siteDist]

theorem siteDist_symm_eq {R : ℕ} [NeZero R] (x y : Site R R) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub x.1 y.1, ← neg_sub x.2 y.2, ZMod.natAbs_valMinAbs_neg,
    ZMod.natAbs_valMinAbs_neg]

theorem fine_dist_le_real (g : Grid) (hg : g.Legal) (x y : g.X) : (siteDist x y : ℝ) ≤
    ((g.L : ℝ) + 1) * ((siteDist (g.index x) (g.index y) : ℝ) + 4) := by
  exact_mod_cast CompactMinimumComparison.fine_dist_le g hg x y

/-- Sites of one block are at bounded distance in units of `L`. -/
theorem same_block_le (g : Grid) (hg : g.Legal) {ρ : ℝ} (hρ1 : ρ ≤ 1)
    (x y : g.X) (h : g.index x = g.index y) :
    1 ≤ Real.exp 16 * Real.exp (-(2 * ρ / g.L) * siteDist x y) := by
  have hL1 : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L from le_trans one_le_two hg.2.1)
  have h1 := fine_dist_le_real g hg x y
  rw [h, siteDist_self_eq, Nat.cast_zero, zero_add] at h1
  have h2 : 2 * ρ / g.L * siteDist x y ≤ 16 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_one.trans_le hL1)]
    have h3 : (siteDist x y : ℝ) ≤ 8 * g.L := by linarith
    exact (mul_le_mul (show 2 * ρ ≤ 2 by linarith) h3 (Nat.cast_nonneg _)
      (by norm_num)).trans_eq (by ring)
  rw [← Real.exp_add]
  exact Real.one_le_exp (by rw [neg_mul]; linarith)

/-- Decay in block distance gives decay in fine distance at rate `1/L`. -/
theorem block_exp_le (g : Grid) (hg : g.Legal) {ρ vh : ℝ} (hρ0 : 0 ≤ ρ) (hρv : ρ ≤ vh / 4)
    (x y : g.X) : Real.exp (-vh * siteDist (g.index x) (g.index y)) ≤
      Real.exp (4 * vh) * Real.exp (-(2 * ρ / g.L) * siteDist x y) := by
  have hL1 : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L from le_trans one_le_two hg.2.1)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  set bd : ℝ := (siteDist (g.index x) (g.index y) : ℝ) with hbd
  have hbd0 : 0 ≤ bd := Nat.cast_nonneg _
  have h2 : 2 * ρ / g.L * siteDist x y ≤ vh * (bd + 4) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_one.trans_le hL1)]
    have h3 : 2 * ρ * ((g.L : ℝ) + 1) ≤ vh * g.L := by
      have h4 : 2 * ρ * ((g.L : ℝ) + 1) ≤ vh / 2 * (2 * g.L) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      linarith
    have h5 := mul_le_mul_of_nonneg_left (fine_dist_le_real g hg x y)
      (show 0 ≤ 2 * ρ by positivity)
    have h6 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ bd + 4 by positivity)
    linarith
  linarith

/-- A weight `exp(c d/L)` with `c ≤ ρ` is absorbed by half of the decay. -/
theorem weighted_exp_le {L ρ c t : ℝ} (hL : 0 < L) (hc : c ≤ ρ) (ht : 0 ≤ t) :
    Real.exp (-(2 * ρ / L) * t) * t ^ 2 * Real.exp (c * t / L) ≤
      t ^ 2 * Real.exp (-(ρ / L) * t) := by
  have h : Real.exp (-(2 * ρ / L) * t) * Real.exp (c * t / L) ≤ Real.exp (-(ρ / L) * t) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : c * t / L ≤ ρ / L * t := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht) hL.le
    have h2 : -(2 * ρ / L) * t = -(ρ / L) * t - ρ / L * t := by ring
    linarith
  rw [mul_right_comm, mul_comm (t ^ 2)]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- Total mass and first moment of a row with exponential decay. -/
theorem row_mass_moment {X : Type*} [Fintype X] (k t : X → ℝ) {B r S0 S2 : ℝ} (hB : 0 ≤ B)
    (ht : ∀ y, 0 ≤ t y) (hk : ∀ y, |k y| ≤ B * Real.exp (-r * t y))
    (h0 : ∑ y, Real.exp (-r * t y) ≤ S0) (h2 : ∑ y, t y ^ 2 * Real.exp (-r * t y) ≤ S2) :
    ∑ y, |k y| ≤ B * S0 ∧ ∑ y, |k y| * t y ≤ B * (S0 + S2) := by
  constructor
  · refine (sum_le_sum fun y _ => hk y).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h0 hB
  · have h1 (y : X) : |k y| * t y ≤
        B * (Real.exp (-r * t y) + t y ^ 2 * Real.exp (-r * t y)) := by
      refine (mul_le_mul_of_nonneg_right (hk y) (ht y)).trans ?_
      have h3 : t y ≤ 1 + t y ^ 2 := by nlinarith only [sq_nonneg (t y - 1 / 2)]
      refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg hB (Real.exp_nonneg _))).trans_eq ?_
      ring
    refine (sum_le_sum fun y _ => h1 y).trans ?_
    rw [← mul_sum, sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add h0 h2) hB

/-- The history derivative is at most one once the strength is large. -/
theorem history_small {Ch ch b : ℝ} (hCh : 0 < Ch) (hch : 0 < ch)
    (hb : max 1 (Real.log Ch / ch) ≤ b) : Ch * Real.exp (-ch * b) ≤ 1 := by
  have h1 : Real.log Ch ≤ ch * b := by
    have h := (le_max_right _ _).trans hb
    rw [div_le_iff₀ hch] at h
    linarith
  have h2 : Ch ≤ Real.exp (ch * b) := (Real.log_le_iff_le_exp hCh).mp h1
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]

/-- The constant of the exponential majorant. -/
@[expose] noncomputable def majorantConst (B C Km DR vh : ℝ) : ℝ :=
  B + 122 * (2 * C + 1) * Real.exp 16 + 4 * DR + 4 * Real.exp (4 * vh) +
    (4 * Km + 24 * (2 * C + 1) + 4 * DR + 4 + 3)

/-- The kernel of the energy is below the exponential majorant. -/
theorem kernel_le {g : Grid} {n d : ℕ} (D : Data g n d) (hg : g.Legal) {B C Km DR ρ vh : ℝ}
    (hC : 0 ≤ C) (hKm : 0 ≤ Km) (hDR : 0 ≤ DR) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρv : ρ ≤ vh / 4)
    (hK : ∀ x y, |D.K x y| ≤ B * Real.exp (-(2 * ρ / g.L) * siteDist x y)) (x y : g.X) :
    D.kernel C Km DR 1 (fun x y => DR * Real.exp (-(2 * ρ / g.L) * siteDist x y))
        (fun x y => Real.exp (-vh * siteDist (g.index x) (g.index y))) x y ≤
      majorantConst B C Km DR vh * Real.exp (-(2 * ρ / g.L) * siteDist x y) := by
  have hE0 : 0 ≤ Real.exp (-(2 * ρ / g.L) * siteDist x y) := Real.exp_nonneg _
  have t2 : (if g.index x = g.index y then 122 * (2 * C + 1) else 0) ≤
      122 * (2 * C + 1) * Real.exp 16 * Real.exp (-(2 * ρ / g.L) * siteDist x y) := by
    split_ifs with h
    · rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (same_block_le g hg hρ1 x y h)
    · positivity
  have t3 := block_exp_le g hg hρ0 hρv x y
  have t4 : (if x = y then 4 * Km + 24 * (2 * C + 1) + 4 * DR + 4 * 1 + 3 else 0) ≤
      (4 * Km + 24 * (2 * C + 1) + 4 * DR + 4 + 3) *
        Real.exp (-(2 * ρ / g.L) * siteDist x y) := by
    split_ifs with h
    · subst y
      rw [siteDist_self_eq, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, mul_one]
    · exact mul_nonneg (by positivity) hE0
  have t1 := hK x y
  unfold Data.kernel majorantConst
  linarith only [t1, t2, t3, t4]

end SigmaModel.CentreDiskExtension
