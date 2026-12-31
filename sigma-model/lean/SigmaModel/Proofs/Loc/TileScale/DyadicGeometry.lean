module

public import SigmaModel.Statements.Loc.Tiles
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Dyadic tile geometry

`LocDyadicTileGeometry.Stmt` formalizes the choice of tile size and the
stiffness comparison in L3225 and L3240, using the scale relation at L253–L260.
-/

public section

open Real Filter

namespace SigmaModel

private theorem exists_dyadic_tile {x : ℝ} {k : ℕ}
    (hx : 2 ≤ x) (hk : x < (2 : ℝ) ^ k) :
    ∃ W : ℕ, 2 ≤ W ∧ IsDyadic W ∧ (W : ℝ) ≤ x ∧ x < 2 * W ∧ 2 * W ∣ 2 ^ k := by
  have hfloor : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  let m := Nat.log 2 ⌊x⌋₊
  have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) (by simpa using hfloor)
  have hlow : ((2 ^ m : ℕ) : ℝ) ≤ x :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0) :
      ((2 ^ m : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have hnext : ⌊x⌋₊ + 1 ≤ 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) ⌊x⌋₊
  have hnext' : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hnext
  rw [pow_succ, mul_comm _ (2 : ℝ)] at hnext'
  have hmk : m < k := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    (by exact_mod_cast hlow.trans_lt hk)
  refine ⟨2 ^ m, ?_, ⟨m, rfl⟩, hlow, ?_, ?_⟩
  · simpa using pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hm
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.lt_floor_add_one x).trans_le hnext'
  · rw [mul_comm 2, ← pow_succ]
    exact pow_dvd_pow 2 hmk

private theorem logLength_add_le_double {n : ℕ} {B : ℝ}
    (hd : 0 < (n : ℝ) - 2) (hB : 2 ≤ B) :
    logLength n B + B / ((n : ℝ) - 2) ≤ logLength n (2 * B) := by
  have hb : 0 < B := by linarith
  have hpi := mul_le_mul_of_nonneg_right pi_gt_three.le hb.le
  have hlog := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  unfold logLength
  rw [← add_div, div_le_div_iff_of_pos_right hd, log_mul (by norm_num) hb.ne']
  linarith only [hB, hpi, hlog]


private theorem remaining_at_shorter_period {n : ℕ} (hn : 3 ≤ n) {β B r R : ℝ}
    (hrem : IsRemaining n β r B) (hB : 2 ≤ B) (hR : 1 ≤ R) (hRr : R ≤ r)
    (hcut : r * B ^ (-4 : ℤ) ≤ R) (hbudget : 4 * log B ≤ B / ((n : ℝ) - 2)) :
    ∃ B', IsRemaining n β R B' ∧ B ≤ B' ∧ B' ≤ 2 * B := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  have hr : 0 < r := by linarith [hrem.1]
  have hR' : 0 < R := by linarith
  have hb : 0 < B := by linarith
  have hlog := log_le_log (mul_pos hr (zpow_pos hb _)) hcut
  rw [log_mul hr.ne' (zpow_pos hb _).ne', log_zpow] at hlog
  norm_num at hlog
  have hgap : log r - log R ≤ 4 * log B := by linarith only [hlog]
  have hlo : logLength n B ≤ logLength n β - log R := by
    rw [hrem.2.2.2]
    linarith only [log_le_log hR' hRr]
  have hhi : logLength n β - log R ≤ logLength n (2 * B) := calc
    _ = logLength n B + (log r - log R) := by rw [hrem.2.2.2]; ring
    _ ≤ logLength n B + B / ((n : ℝ) - 2) :=
      add_le_add_right (hgap.trans hbudget) _
    _ ≤ _ := logLength_add_le_double hd hB
  have hmono := logLength_strictMonoOn hn
  have hmin : logLength n (2 * π)⁻¹ ≤ logLength n B :=
    hmono.monotoneOn (Set.mem_Ici.mpr le_rfl) hrem.2.2.1 hrem.2.2.1
  obtain ⟨B', hB'⟩ := exists_isRemaining hn hR hrem.2.1 (hmin.trans hlo)
  have hbranch : (2 * π)⁻¹ ≤ 2 * B := hrem.2.2.1.trans (by linarith)
  rw [← hB'.2.2.2] at hlo hhi
  exact ⟨B', hB', (hmono.le_iff_le hrem.2.2.1 hB'.2.2.1).mp hlo,
    (hmono.le_iff_le hB'.2.2.1 hbranch).mp hhi⟩


private theorem tile_cutoff_bounds {r B : ℝ} (hB : 2 ≤ B) (hsize : B ^ (20 : ℕ) < r) :
    2 ≤ r * B ^ (-4 : ℤ) ∧ r * B ^ (-4 : ℤ) < r := by
  have hb : 0 < B := by linarith
  have hp4 : 0 < B ^ (4 : ℕ) := pow_pos hb _
  have hp4one : 1 < B ^ (4 : ℕ) := by
    simpa only [pow_zero] using
      pow_lt_pow_right₀ (by linarith : 1 < B) (by decide : 0 < 4)
  have h16 : B ≤ B ^ (16 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ B) (by decide : 1 ≤ 16)
  have hr : 0 < r := (pow_pos hb 20).trans hsize
  rw [zpow_neg, show B ^ (4 : ℤ) = B ^ (4 : ℕ) from zpow_natCast B 4, ← div_eq_mul_inv]
  refine ⟨(le_div_iff₀ hp4).mpr ?_, (div_lt_iff₀ hp4).mpr ?_⟩
  · calc
      2 * B ^ (4 : ℕ) ≤ B ^ (16 : ℕ) * B ^ (4 : ℕ) :=
        mul_le_mul_of_nonneg_right (hB.trans h16) hp4.le
      _ = B ^ (20 : ℕ) := (pow_add B 16 4).symm
      _ ≤ r := hsize.le
  · simpa only [mul_one] using mul_lt_mul_of_pos_left hp4one hr


theorem LocDyadicTileGeometry.proof : LocDyadicTileGeometry.Stmt := by
  intro n L hn hL hdyadic
  obtain ⟨k, hk⟩ := hdyadic
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let d : ℝ := (n : ℝ) - 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hcoef : 0 < 4 * d := by positivity
  obtain ⟨A, hA⟩ := eventually_atTop.mp (isLittleO_log_id_atTop.bound (inv_pos.mpr hcoef))
  refine ⟨max 2 A, (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  intro β j B hrem hlarge hsize
  have hB : 2 ≤ B := (le_max_left 2 A).trans hlarge
  have hb : 0 ≤ B := by linarith
  have hlog : log B ≤ (4 * d)⁻¹ * B := by
    simpa only [Real.norm_eq_abs, id_eq, abs_of_nonneg hb,
      abs_of_nonneg (log_nonneg (by linarith : 1 ≤ B))] using
      hA B ((le_max_right 2 A).trans hlarge)
  rw [inv_mul_eq_div] at hlog
  have hbudget : 4 * log B ≤ B / d :=
    (le_div_iff₀ hd).mpr (by linarith only [(le_div_iff₀ hcoef).mp hlog])
  obtain ⟨hmin, hmax⟩ := tile_cutoff_bounds hB hsize
  have hperiod : (L : ℝ) ^ j = (2 : ℝ) ^ (k * j) := by
    simp only [hk, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  obtain ⟨W, hW, hWd, hlo, hhi, hdiv⟩ := exists_dyadic_tile hmin (hmax.trans_eq hperiod)
  have hdvd : 2 * W ∣ L ^ j := by rw [hk, ← pow_mul]; exact hdiv
  refine ⟨W, ⟨by omega⟩, hW, hWd, hlo, hhi, hdvd, ?_⟩
  exact remaining_at_shorter_period hn hrem hB
    (by exact_mod_cast (show 1 ≤ 2 * W by omega))
    (by exact_mod_cast Nat.le_of_dvd (pow_pos (by omega : 0 < L) j) hdvd)
    hhi.le hbudget

end SigmaModel
