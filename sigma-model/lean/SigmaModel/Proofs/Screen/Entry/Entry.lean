module

public import SigmaModel.Statements.Screen.Entry
public import SigmaModel.Statements.Cost.Trace
public import SigmaModel.Statements.Loc.Pressure
import SigmaModel.Proofs.Cluster.Geometry.Scale
import SigmaModel.Proofs.Model.Literal.GridRemaining
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Linarith

/-!
# Screening entry
`ScreenEntry.Stmt`, L5705–L5725, with the logarithmic bound used at L5881.
-/

public section

open MeasureTheory Real
open scoped ENNReal

namespace SigmaModel

private theorem entry_logLength_lower {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) :
    b ≤ ((n : ℝ) - 2) * logLength n b := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  rw [logLength, mul_div_cancel₀ _ hd.ne']
  have hπ : 2 ≤ 2 * π := by linarith [pi_gt_three]
  linarith [log_le_sub_one_of_pos hb, mul_le_mul_of_nonneg_right hπ hb.le]

private theorem entry_branch_le_one : (2 * π)⁻¹ ≤ (1 : ℝ) := by
  have hπ := pi_gt_three
  exact (inv_le_iff_one_le_mul₀ (by positivity)).2 (by linarith)

private theorem entry_log_bracket {n L j₀ : ℕ} {H β : ℝ}
    (hn : 3 ≤ n) (hL : 1 < (L : ℝ)) (hH : 1 ≤ H) (hβ : H ≤ β)
    (hj : j₀ ≤ gridTop n L H β) :
    let r := screenBase n L j₀ H β
    logLength n H + j₀ * log L ≤ logLength n β - log (r : ℝ) ∧
      logLength n β - log (r : ℝ) ≤ logLength n H + ((j₀ : ℝ) + 1) * log L := by
  have hlog := log_pos hL
  have hHbranch := entry_branch_le_one.trans hH
  have hΦ := (logLength_strictMonoOn hn).monotoneOn hHbranch (hHbranch.trans hβ) hβ
  let a := (logLength n β - logLength n H) / log L
  have hlo := (le_div_iff₀ hlog).1 (Nat.floor_le (div_nonneg (sub_nonneg.mpr hΦ) hlog.le))
  have hhi := (div_lt_iff₀ hlog).1 (Nat.lt_floor_add_one a)
  change (gridTop n L H β : ℝ) * log L ≤ logLength n β - logLength n H at hlo
  change logLength n β - logLength n H < ((gridTop n L H β : ℝ) + 1) * log L at hhi
  simp only [screenBase, Nat.cast_pow, log_pow, Nat.cast_sub hj]
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

private theorem entry_remaining_ge {n : ℕ} (hn : 3 ≤ n) {β s r K B : ℝ}
    (hK : 1 ≤ K) (hsr : s ≤ r) (hr : logLength n K ≤ logLength n β - log r)
    (hB : IsRemaining n β s B) : K ≤ B := by
  apply ((logLength_strictMonoOn hn).le_iff_le
    (entry_branch_le_one.trans hK) hB.2.2.1).mp
  rw [hB.2.2.2]
  exact hr.trans (sub_le_sub_left (log_le_log (zero_lt_one.trans_le hB.1) hsr) _)

private theorem entry_stiffness_weight {n : ℕ} (hn : 3 ≤ n) {β s r B A : ℝ}
    (hr : 0 < r) (hB : IsRemaining n β s B) (hBpos : 0 < B)
    (hA : logLength n β - log r ≤ A) :
    B ≤ (((n : ℝ) - 2) * max 1 A) * screenLog r s := by
  have hs := zero_lt_one.trans_le hB.1
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
  have hlog : logLength n B ≤ max 1 A * screenLog r s := by
    rw [hB.2.2.2, screenLog, log_div hr.ne' hs.ne']
    have hmax : log r - log s ≤ max 0 (log r - log s) := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) A)
      (le_max_left 0 (log r - log s))
    nlinarith only [hA, hmax, hmul, le_max_right (1 : ℝ) A]
  rw [mul_assoc]
  exact (entry_logLength_lower hn hBpos).trans (mul_le_mul_of_nonneg_left hlog hd)

private theorem entry_period_bounds {n r : ℕ} {β K A : ℝ} (hr : 0 < r)
    (hlo : logLength n K + log 32 ≤ logLength n β - log (r : ℝ))
    (hhi : logLength n β - log (r : ℝ) ≤ A) :
    let R := 2 * screenWidth r
    3 ≤ R ∧ (r : ℝ) ≤ R ∧
      logLength n K ≤ logLength n β - log (R : ℝ) ∧
      logLength n β - log (R : ℝ) ≤ A := by
  have heq : 2 * screenWidth r = 32 * r := by norm_num [screenWidth, ← Nat.mul_assoc]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  dsimp only
  rw [heq, Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  rw [log_mul (by norm_num : (32 : ℝ) ≠ 0) hr'.ne']
  refine ⟨by omega, by linarith, by linarith only [hlo], ?_⟩
  linarith only [hhi, log_nonneg (by norm_num : (1 : ℝ) ≤ 32)]

private theorem entry_period_stiffness {n R : ℕ} {β K A : ℝ} (hn : 3 ≤ n)
    (hβ : 1 ≤ β) (hK : 1 ≤ K) (hR : 3 ≤ R)
    (hlo : logLength n K ≤ logLength n β - log (R : ℝ))
    (hhi : logLength n β - log (R : ℝ) ≤ A) :
    ∃ D, IsRemaining n β R D ∧ K ≤ D ∧ D ≤ ((n : ℝ) - 2) * max 1 A := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hbranch := entry_branch_le_one.trans hK
  have hmin := (logLength_strictMonoOn hn).monotoneOn le_rfl hbranch hbranch
  obtain ⟨D, hD⟩ := exists_isRemaining hn hR' (entry_branch_le_one.trans hβ) (hmin.trans hlo)
  have hKD := entry_remaining_ge hn hK le_rfl hlo hD
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨D, hD, hKD, (entry_logLength_lower hn (zero_lt_one.trans_le (hK.trans hKD))).trans ?_⟩
  rw [hD.2.2.2]
  exact mul_le_mul_of_nonneg_left (hhi.trans (le_max_right _ _)) (by linarith)

private theorem entry_normalize_trace {n t w L r j : ℕ} {β B M : ℝ}
    (hβ : 0 < β) (a : Site t w) (μ : Measure (Config (Site t w) n))
    (htrace : eLpNorm (FormCalc.traceRatio (n := n) β ((L : ℝ) ^ j / B) a (L ^ j)) 12 μ ≤
      ENNReal.ofReal (2 * (B / β)))
    (hB : B ≤ M * screenLog r ((L : ℝ) ^ j)) :
    eLpNorm (screenTraceTest L r j β B a) 12 μ ≤ ENNReal.ofReal (2 * M) := by
  let b := screenLog r ((L : ℝ) ^ j)
  have hb : 0 < b := zero_lt_one.trans_le (le_add_of_nonneg_right (le_max_left _ _))
  have hf : screenTraceTest (n := n) L r j β B a =
      (β / b) • FormCalc.traceRatio (n := n) β ((L : ℝ) ^ j / B) a (L ^ j) := by
    funext η
    simp only [screenTraceTest, Pi.smul_apply, smul_eq_mul, b]
    ring
  rw [hf, eLpNorm_const_smul, Real.enorm_eq_ofReal (div_nonneg hβ.le hb.le)]
  refine (mul_le_mul_right htrace (ENNReal.ofReal (β / b))).trans ?_
  rw [← ENNReal.ofReal_mul (div_nonneg hβ.le hb.le)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (β / b) * (2 * (B / β)) = 2 * (B / b) := by field_simp
    _ ≤ 2 * M := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mpr hB) (by norm_num)

theorem ScreenEntry.proof_of (hpressure : LocSquareExcess.Stmt)
    (hcost : CostTraceFactorTwo.Stmt) : ScreenEntry.Stmt := by
  classical
  intro n hn
  obtain ⟨Cp, Kp, _, _, hpressure⟩ := hpressure n hn
  obtain ⟨L₀, hL₀, hcost⟩ := hcost n hn
  refine ⟨L₀, hL₀, fun L hL hdy => ?_⟩
  obtain ⟨H₀, hH₀, hcost⟩ := hcost L hL hdy
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  obtain ⟨Kt, hKt, hcost⟩ := hcost H hH 12 1 (by norm_num) le_rfl
  have hH₁ := hH₀.trans hH
  have hL₂ := hL₀.trans hL
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  let K := max Kp Kt
  have hK : 1 ≤ K := hKt.trans (le_max_right _ _)
  obtain ⟨j₀, hjbuffer⟩ :=
    exists_nat_ge ((logLength n K + log 32 - logLength n H) / log L)
  have hbuffer : logLength n K + log 32 ≤ logLength n H + j₀ * log L := by
    have := (div_le_iff₀ (log_pos hL')).mp hjbuffer
    linarith
  let A := logLength n H + ((j₀ : ℝ) + 1) * log L
  let M := ((n : ℝ) - 2) * max 1 A
  obtain ⟨c, Cs, β₀, hc, hCs, hβ₀, hscale⟩ := ScreenScale.proof n hn L hL₂ hdy H hH₁ j₀
  let C := max Cs (max (2 * M) (((n : ℝ) - 1) / 2 * M + Cp))
  have hCsC : Cs ≤ C := le_max_left _ _
  refine ⟨j₀, c, C, β₀, hc, hCs.trans_le hCsC, hβ₀, fun β hβ => ?_⟩
  have hHβ := hβ₀.trans hβ
  have hβ₁ := hH₁.trans hHβ
  obtain ⟨hj₀, hr, hcr, hrC, hlogβ⟩ := hscale β hβ
  refine ⟨hj₀, ?_⟩
  let J := gridTop n L H β - j₀
  let r := screenBase n L j₀ H β
  let R := 2 * screenWidth r
  have hbracket := entry_log_bracket hn hL' hH₁ hHβ hj₀
  obtain ⟨hR, hrR, hlo, hhi⟩ := entry_period_bounds hr (hbuffer.trans hbracket.1) hbracket.2
  obtain ⟨D, hD, hKD, hDM⟩ := entry_period_stiffness hn hβ₁ hK hR hlo hhi
  have hJ : J ≤ gridTop n L H β := Nat.sub_le ..
  have hexists (j : ℕ) : ∃ b : ℝ, j ≤ J → IsRemaining n β ((L : ℝ) ^ j) b := by
    by_cases hj : j ≤ J
    · obtain ⟨b, hb, _⟩ := GridRemaining.proof n hn L hL₂ H β
        (entry_branch_le_one.trans hH₁) hHβ j (hj.trans hJ)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨1, fun h => (hj h).elim⟩
  choose B hB using hexists
  have hKB (j : ℕ) (hj : j ≤ J) : K ≤ B j := by
    apply entry_remaining_ge hn hK _ hlo (hB j hj)
    exact (pow_le_pow_right₀ hL'.le hj).trans
      (by simpa only [r, J, screenBase, Nat.cast_pow] using hrR)
  have hnorm := hcost β hHβ J hJ B hB ((le_max_right Kp Kt).trans (hKB J le_rfl))
  refine ⟨hcr, hrC.trans (mul_le_mul_of_nonneg_right hCsC (exp_pos _).le), ?_, ⟨B, ?_, ?_⟩⟩
  · intro p _ hp
    have hlogD : log D ≤ M := by
      linarith only [log_le_sub_one_of_pos (zero_lt_one.trans_le (hK.trans hKD)), hDM]
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hcoef : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith only [hn']
    calc
      excess n β p R R ≤ ((n : ℝ) - 1) / 2 * log D + Cp :=
        hpressure β p hp R hR D hD ((le_max_left Kp Kt).trans hKD)
      _ ≤ ((n : ℝ) - 1) / 2 * M + Cp :=
        add_le_add_left (mul_le_mul_of_nonneg_left hlogD hcoef) Cp
      _ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  · have hb : 0 ≤ screenLog (r : ℝ) 1 :=
      zero_le_one.trans (le_add_of_nonneg_right (le_max_left _ _))
    exact ⟨hβ₁, hlogβ.trans (mul_le_mul_of_nonneg_right hCsC hb),
      fun j hj => ⟨hK.trans (hKB j hj), hB j hj⟩⟩
  · intro _ j hj a
    have hdiv : L ^ j ∣ R := by
      change L ^ j ∣ 2 * screenWidth (L ^ J)
      simpa only [screenWidth, ← Nat.mul_assoc] using
        (Nat.pow_dvd_pow L hj).trans (dvd_mul_left (L ^ J) (2 * 16))
    have hraw := (hnorm j (Nat.lt_succ_of_le hj)).2 R hR hdiv a
    have htrace :
        eLpNorm (FormCalc.traceRatio β ((L : ℝ) ^ j / B j) a (L ^ j))
          12 (torusLaw β R R n) ≤ ENNReal.ofReal (2 * (B j / β)) := by
      simpa only [rpow_neg_one, div_eq_mul_inv, ENNReal.ofReal_ofNat] using hraw
    have hweight := entry_stiffness_weight hn (by exact_mod_cast hr)
      (hB j hj) (zero_lt_one.trans_le (hK.trans (hKB j hj))) hbracket.2
    exact (entry_normalize_trace (zero_lt_one.trans_le hβ₁) a _ htrace hweight).trans
      (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _)))

end SigmaModel
