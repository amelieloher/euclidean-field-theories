module

public import SigmaModel.Statements.Gap.Summation
import SigmaModel.Proofs.Cal.MeanNorm.Estimates

/-!
# `GapTerminalScale`: the terminal factor and the variance sum

Target `GapTerminalScale.Stmt` (`Statements/Gap/Summation.lean`), P2:L6254, L6262–6264 and
L6318–6327.

The level number `J = ⌊(Φ β - Φ H - D₀) / log L⌋` gives `L^J ≍ exp (Φ β)` with constants that
depend on `H`. Since `H ≤ b J ≤ H + B`, the gradient comparison from level `0` to level `J`
gives `G J ≍ L^(2 J) / β`.
-/

public section

open Real

namespace SigmaModel.GapTerminalScale

/-- The floor in the number of levels, read in exponential form. -/
private theorem pow_floor_bounds {ℓ x y D B : ℝ} (hℓ : 1 < ℓ) (hyx : y ≤ x) (hD : 0 ≤ D)
    (hDB : D ≤ B) :
    ℓ ^ ⌊(x - y - D) / log ℓ⌋₊ * exp y ≤ exp x ∧
      exp x ≤ ℓ ^ ⌊(x - y - D) / log ℓ⌋₊ * (ℓ * exp (y + B)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hlog : 0 < log ℓ := log_pos hℓ
  set J := ⌊(x - y - D) / log ℓ⌋₊ with hJ
  have hpow : ℓ ^ J = exp ((J : ℝ) * log ℓ) := by rw [exp_nat_mul, exp_log hℓ0]
  constructor
  · rw [hpow, ← exp_add, exp_le_exp]
    have h : (J : ℝ) * log ℓ ≤ x - y := by
      rcases le_total 0 ((x - y - D) / log ℓ) with h0 | h0
      · have h1 := (le_div_iff₀ hlog).mp (Nat.floor_le h0)
        rw [← hJ] at h1
        linarith
      · rw [hJ, Nat.floor_of_nonpos h0, Nat.cast_zero, zero_mul]
        linarith
    linarith
  · have h : (x - y - D) < ((J : ℝ) + 1) * log ℓ :=
      (div_lt_iff₀ hlog).mp (Nat.lt_floor_add_one _)
    have h2 : ℓ ^ J * (ℓ * exp (y + B)) = exp ((J : ℝ) * log ℓ + (log ℓ + (y + B))) := by
      rw [hpow, exp_add ((J : ℝ) * log ℓ), exp_add (log ℓ), exp_log hℓ0]
    rw [h2, exp_le_exp]
    linarith

/-- `GapTerminalScale`, P2:L6254, L6262–6264 and L6318–6327. -/
theorem proof : GapTerminalScale.Stmt := by
  intro n L hn hL B hB
  refine ⟨1, le_rfl, fun H hH => ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hB0 : 0 < B := by linarith
  have hH0 : 0 < H := by linarith
  set e : ℝ := exp (logLength n H) with he
  set M : ℝ := (L : ℝ) * exp (logLength n H + B) with hM
  have he0 : 0 < e := exp_pos _
  have hM0 : 0 < M := mul_pos (by linarith) (exp_pos _)
  set C₁ : ℝ := B * (H + B) / e ^ 2 with hC₁
  set C₂ : ℝ := M ^ 2 * B with hC₂
  set C₃ : ℝ := 2 / e ^ 2 with hC₃
  have hC₁0 : 0 < C₁ := div_pos (mul_pos hB0 (by linarith)) (pow_pos he0 2)
  have hC₂0 : 0 < C₂ := mul_pos (pow_pos hM0 2) hB0
  have hC₃0 : 0 < C₃ := div_pos two_pos (pow_pos he0 2)
  refine ⟨C₁ + C₂ + C₃, by linarith, ?_⟩
  rintro β hβ J b G ⟨⟨D, hD, hDB, hJ⟩, hb0, hG0, hbJ, hlev, hcomp⟩
  have hβ0 : 0 < β := by linarith
  have hfloor := pow_floor_bounds (ℓ := (L : ℝ)) (by linarith)
    (CalMeanNorm.logLength_le hn hH hβ) hD hDB
  have hJ' : J = ⌊(logLength n β - logLength n H - D) / log (L : ℝ)⌋₊ := hJ
  rw [← hJ', ← he, ← hM] at hfloor
  set T : ℝ := tBeta n β with hT
  set P : ℝ := (L : ℝ) ^ (2 * J) / β with hP
  have hT0 : 0 < T := div_pos (pow_pos (exp_pos _) 2) hβ0
  have hPpow : (L : ℝ) ^ (2 * J) = ((L : ℝ) ^ J) ^ 2 := by rw [mul_comm, pow_mul]
  have hP0 : 0 ≤ P := div_nonneg (pow_nonneg (by linarith) _) hβ0.le
  -- `L^(2J)/β` against the unit of time
  have hPT : P * e ^ 2 ≤ T := by
    have h := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by linarith) _) he0.le) hfloor.1 2
    rw [mul_pow, ← hPpow] at h
    rw [hP, hT, tBeta, rBeta, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h hβ0.le
  have hTP : T ≤ M ^ 2 * P := by
    have h := pow_le_pow_left₀ (exp_pos _).le hfloor.2 2
    rw [mul_pow, ← hPpow] at h
    rw [hP, hT, tBeta, rBeta, mul_div_assoc', mul_comm (M ^ 2)]
    exact div_le_div_of_nonneg_right h hβ0.le
  have hPT' : P ≤ T / e ^ 2 := (le_div_iff₀ (pow_pos he0 2)).mpr hPT
  -- the terminal factor against `L^(2J)/β`
  have hcJ := hcomp 0 J (Nat.zero_le _) le_rfl
  rw [hG0, div_one, hb0, Nat.sub_zero] at hcJ
  have hbJH : H ≤ b J := (hlev J le_rfl).1
  have hGup : G J ≤ B * (H + B) * P := by
    refine hcJ.2.trans ?_
    have h : B * ((L : ℝ) ^ (2 * J) * (b J / β)) = B * b J * P := by rw [hP]; ring
    rw [h]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbJ hB0.le) hP0
  have hGlo : P ≤ B * G J := by
    have h := (div_le_iff₀ hB0).mp hcJ.1
    have h2 : (L : ℝ) ^ (2 * J) * (b J / β) = b J * P := by rw [hP]; ring
    rw [h2] at h
    have h3 : P ≤ b J * P := le_mul_of_one_le_left hP0 (by linarith)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · calc G J ≤ B * (H + B) * P := hGup
      _ ≤ B * (H + B) * (T / e ^ 2) :=
          mul_le_mul_of_nonneg_left hPT' (mul_nonneg hB0.le (by linarith))
      _ = C₁ * T := by rw [hC₁]; ring
      _ ≤ (C₁ + C₂ + C₃) * T := mul_le_mul_of_nonneg_right (by linarith) hT0.le
  · have hGJ : 0 ≤ G J := (hlev J le_rfl).2.1.le
    calc T ≤ M ^ 2 * P := hTP
      _ ≤ M ^ 2 * (B * G J) := mul_le_mul_of_nonneg_left hGlo (sq_nonneg _)
      _ = C₂ * G J := by rw [hC₂]; ring
      _ ≤ (C₁ + C₂ + C₃) * G J := mul_le_mul_of_nonneg_right (by linarith) hGJ
  · have h1 : β⁻¹ ≤ P := by
      rw [hP, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (one_le_pow₀ (by linarith)) hβ0.le
    calc β⁻¹ + P ≤ 2 * (T / e ^ 2) := by linarith
      _ = C₃ * T := by rw [hC₃]; ring
      _ ≤ (C₁ + C₂ + C₃) * T := mul_le_mul_of_nonneg_right (by linarith) hT0.le

end SigmaModel.GapTerminalScale
