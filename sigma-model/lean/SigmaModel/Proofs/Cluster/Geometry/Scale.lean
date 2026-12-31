module

public import SigmaModel.Statements.Cluster.Geometry
import Mathlib.Tactic.Linarith

/-!
# Entry scale

`ScreenScale` is the comparison of the entry scale with the unit of length
in L5705–L5709 and L5715–L5723, with the entry domain made explicit.
It also proves the logarithmic bound used at L5881.
-/

public section

namespace SigmaModel

private theorem logLength_lower {n : ℕ} {β : ℝ} (hn : 3 ≤ n) (hβ : 0 < β) :
    β / ((n : ℝ) - 2) ≤ logLength n β := by
  unfold logLength
  apply div_le_div_of_nonneg_right
  · have hπ : 3 < Real.pi := Real.pi_gt_three
    nlinarith [Real.log_le_sub_one_of_pos hβ, mul_nonneg (sub_nonneg.mpr hπ.le) hβ.le]
  · have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

private theorem screenBase_log_bounds {n L j : ℕ} {H β : ℝ} (hL : 2 ≤ L)
    (hEntry : logLength n H + j * Real.log L ≤ logLength n β) :
    j ≤ gridTop n L H β ∧
      logLength n β - (logLength n H + (j + 1 : ℝ) * Real.log L) ≤
        Real.log (screenBase n L j H β) ∧
      Real.log (screenBase n L j H β) ≤
        logLength n β - (logLength n H + j * Real.log L) := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog := Real.log_pos hL'
  let a := (logLength n β - logLength n H) / Real.log L
  have hja : (j : ℝ) ≤ a := (le_div_iff₀ hlog).mpr (by linarith)
  have hj : j ≤ gridTop n L H β := Nat.le_floor hja
  have ha : 0 ≤ a := (Nat.cast_nonneg j).trans hja
  have hlower := (le_div_iff₀ hlog).mp (Nat.floor_le ha)
  have hupper := (div_lt_iff₀ hlog).mp (Nat.lt_floor_add_one a)
  change (gridTop n L H β : ℝ) * Real.log L ≤ _ at hlower
  change _ < ((gridTop n L H β : ℝ) + 1) * Real.log L at hupper
  refine ⟨hj, ?_⟩
  simp only [screenBase, Nat.cast_pow, Real.log_pow, Nat.cast_sub hj]
  constructor <;> linarith

theorem ScreenScale.proof : ScreenScale.Stmt := by
  intro n hn L hL _ H hH j
  let d := (n : ℝ) - 2
  let A := logLength n H + j * Real.log L
  let K := logLength n H + (j + 1 : ℝ) * Real.log L
  let C := max (Real.exp (-A)) (2 * d)
  have hd : 0 < d := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [d]
    linarith
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog := Real.log_pos hL'
  refine ⟨Real.exp (-K), C, max H (2 * d * max 1 K), Real.exp_pos _,
    (Real.exp_pos _).trans_le (le_max_left _ _), le_max_left _ _, ?_⟩
  intro β hβ
  have hβpos : 0 < β := by linarith [hH.trans ((le_max_left H _).trans hβ)]
  have hlinear := logLength_lower hn hβpos
  change β / d ≤ logLength n β at hlinear
  have hbuffer : 2 * max 1 K ≤ logLength n β := by
    apply le_trans ((le_div_iff₀ hd).mpr _) hlinear
    calc
      (2 * max 1 K) * d = 2 * d * max 1 K := by ring
      _ ≤ β := (le_max_right H _).trans hβ
  have hK : 2 * K ≤ logLength n β :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 K) (by norm_num)).trans hbuffer
  have hΦ : 0 ≤ logLength n β := (div_nonneg hβpos.le hd.le).trans hlinear
  have hEntry : A ≤ logLength n β := by
    dsimp [A, K] at hK ⊢
    linarith
  obtain ⟨hj, hlo, hhi⟩ := screenBase_log_bounds hL hEntry
  have hr : 0 < screenBase n L j H β := pow_pos (by omega : 0 < L) _
  have hr' : (0 : ℝ) < screenBase n L j H β := by exact_mod_cast hr
  refine ⟨hj, hr, ?_, ?_, ?_⟩
  · rw [rBeta, ← Real.exp_add, ← Real.exp_log hr']
    apply Real.exp_le_exp.mpr
    change logLength n β - K ≤ _ at hlo
    linarith
  · calc
      (screenBase n L j H β : ℝ) ≤ Real.exp (-A) * rBeta n β := by
        rw [rBeta, ← Real.exp_add, ← Real.exp_log hr']
        apply Real.exp_le_exp.mpr
        change _ ≤ logLength n β - A at hhi
        linarith
      _ ≤ C * rBeta n β := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hlogR : Real.log (screenBase n L j H β) ≤ screenLog (screenBase n L j H β) 1 := by
      simpa only [screenLog, div_one] using
        (le_max_right 0 (Real.log (screenBase n L j H β))).trans
          (le_add_of_nonneg_left zero_le_one)
    have hnonneg : 0 ≤ screenLog (screenBase n L j H β) 1 := by
      unfold screenLog
      linarith [le_max_left 0 (Real.log ((screenBase n L j H β : ℝ) / 1))]
    have hlog2 : logLength n β ≤ 2 * Real.log (screenBase n L j H β) := by
      change logLength n β - K ≤ _ at hlo
      linarith
    calc
      β ≤ logLength n β * d := (div_le_iff₀ hd).mp hlinear
      _ ≤ (2 * Real.log (screenBase n L j H β)) * d :=
        mul_le_mul_of_nonneg_right hlog2 hd.le
      _ = (2 * d) * Real.log (screenBase n L j H β) := by ring
      _ ≤ (2 * d) * screenLog (screenBase n L j H β) 1 :=
        mul_le_mul_of_nonneg_left hlogR (by positivity)
      _ ≤ C * screenLog (screenBase n L j H β) 1 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg

end SigmaModel
