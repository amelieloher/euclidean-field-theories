module

public import SigmaModel.Defs.Hist.Hypotheses
import SigmaModel.Proofs.Loc.Near.Scales
import Mathlib.Tactic.Linarith

/-! # Absorption of the path count for `CalPathBound`, P2:L4637–4640 -/

public section

namespace SigmaModel.CalPathBound

open Hist Filter

private theorem square_log_small {C : ℝ} (hC : 1 ≤ C) (P : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, logarithmic C P b ^ 2 ≤ ε * b := by
  let M := C ^ 2 * (2 : ℝ) ^ (P * 2)
  have hM : 0 < M := by dsimp [M]; positivity
  filter_upwards [LocNear.log_bounded_by_strength (P * 2) (div_pos hε hM),
    eventually_ge_atTop (Real.exp 1)] with b hb hlarge
  have hbpos := (Real.exp_pos 1).trans_le hlarge
  have hl : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hbpos).mpr hlarge
  calc
    logarithmic C P b ^ 2 = C ^ 2 * (1 + Real.log b) ^ (P * 2) := by
      rw [logarithmic, mul_pow, ← pow_mul]
    _ ≤ C ^ 2 * (2 * Real.log b) ^ (P * 2) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
        (sq_nonneg C)
    _ = M * Real.log b ^ (P * 2) := by rw [mul_pow, mul_assoc]
    _ ≤ M * (ε / M * b) := mul_le_mul_of_nonneg_left hb hM.le
    _ = ε * b := by rw [← mul_assoc, mul_div_cancel₀ _ hM.ne']

/-- Large strength pays for the logarithmic patch radius and the number of jumps. -/
theorem exists_strength_threshold {C a : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (P : ℕ) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀,
      let q := ⌈logarithmic C P b⌉₊
      let K : ℕ := ⌊C⌋₊ * (2 * (8 * q) + 1) ^ 2
      0 < q ∧ (q : ℝ) ≤ b ∧ 2 * (K : ℝ) ≤ a * b / 4 := by
  let ε := min (1 / 2 : ℝ) (a / (8 * 33 ^ 2 * C))
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hε : 0 < ε := lt_min (by norm_num) (div_pos ha (by positivity))
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp (square_log_small hC P hε)
  refine ⟨max b₁ 1, le_max_right _ _, fun b hb => ?_⟩
  have hbpos : 0 ≤ b := zero_le_one.trans ((le_max_right _ _).trans hb)
  have hD : 1 ≤ logarithmic C P b := by
    unfold logarithmic
    have hlog := Real.log_nonneg ((le_max_right _ _).trans hb)
    exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))
  let D := logarithmic C P b
  let q := ⌈D⌉₊
  have hq : D ≤ (q : ℝ) := Nat.le_ceil _
  have hq₂ : (q : ℝ) ≤ 2 * D := (Nat.ceil_lt_add_one (zero_le_one.trans hD)).le.trans (by
    change D + 1 ≤ 2 * D
    linarith)
  have hD₂ : D ^ 2 ≤ ε * b := hb₁ b ((le_max_left _ _).trans hb)
  refine ⟨by exact_mod_cast (show (0 : ℝ) < (q : ℝ) from by linarith), ?_, ?_⟩
  · have hεb := mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) (a / (8 * 33 ^ 2 * C))) hbpos
    change ε * b ≤ (1 / 2 : ℝ) * b at hεb
    have hDD : D ≤ D ^ 2 := by nlinarith
    exact hq₂.trans (by linarith)
  · have hf : (⌊C⌋₊ : ℝ) ≤ C := Nat.floor_le hCpos.le
    have hg : 2 * (8 * (q : ℝ)) + 1 ≤ 33 * D := by linarith
    have hεb := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (a / (8 * 33 ^ 2 * C))) hbpos
    calc
      _ = 2 * ((⌊C⌋₊ : ℝ) * (2 * (8 * (q : ℝ)) + 1) ^ 2) := by push_cast; rfl
      _ ≤ 2 * (C * (33 * D) ^ 2) := by
        gcongr
      _ = (2 * 33 ^ 2 * C) * D ^ 2 := by ring
      _ ≤ (2 * 33 ^ 2 * C) * (a / (8 * 33 ^ 2 * C) * b) :=
        mul_le_mul_of_nonneg_left (hD₂.trans hεb) (by positivity)
      _ = a * b / 4 := by field_simp; ring

/-- The probability times the number of prefixes decays exponentially in the block radius. -/
theorem path_factor_le {q K s : ℕ} {a b : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hqb : (q : ℝ) ≤ b) (hK : 2 * (K : ℝ) ≤ a * b / 4) :
    ((K : ℝ) * (2 * Real.exp (-(a * b / 2)))) ^ (s / (8 * q) + 1) ≤
      Real.exp (-(a / 32) * s) := by
  let p := s / (8 * q) + 1
  have hp : s < 8 * q * p := Nat.lt_mul_div_succ s (by omega)
  have hp' : (s : ℝ) < 8 * (q : ℝ) * (p : ℝ) := by exact_mod_cast hp
  have hs : (s : ℝ) ≤ 8 * b * (p : ℝ) := hp'.le.trans (by gcongr)
  have hbase : (K : ℝ) * (2 * Real.exp (-(a * b / 2))) ≤ Real.exp (-(a * b / 4)) := by
    rw [← mul_assoc, show -(a * b / 4) = a * b / 4 + -(a * b / 2) by ring, Real.exp_add]
    have h := Real.add_one_le_exp (a * b / 4)
    have he : a * b / 4 ≤ Real.exp (a * b / 4) := by linarith
    exact mul_le_mul_of_nonneg_right
      (by simpa only [mul_comm (K : ℝ)] using hK.trans he) (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (-(a * b / 4)) ^ p := pow_le_pow_left₀ (by positivity) hbase p
    _ = Real.exp ((p : ℝ) * (-(a * b / 4))) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hs ha.le])

end SigmaModel.CalPathBound
