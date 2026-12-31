module

public import SigmaModel.Proofs.Loc.PressureShape.Shape
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
public import SigmaModel.Statements.Loc.PressureAssembly
public import SigmaModel.Proofs.Loc.Score.Scales

/-! LocPressure, LocPressureMesh and LocSquareExcess (L3122–L3129, L3202–L3216, L3240).
The node estimate is the open input; the square bound absorbs the vanishing error. -/

public section

namespace SigmaModel

theorem LocPressure.proof_of (nodes : LocPressureNodes.Stmt) : LocPressure.Stmt :=
  locPressureFromNodes nodes LocShapeInterpolation.proof LocRectanglePressure.proof

theorem LocPressureMesh.proof_of (nodes : LocPressureNodes.Stmt) : LocPressureMesh.Stmt :=
  locPressureMeshAssembly nodes LocShapeInterpolation.proof LocRectanglePressure.proof

open Filter in
private theorem square_error_bound (A : ℕ) :
    ∃ T : ℝ, 1 < T ∧ ∀ B : ℝ, T ≤ B →
      ∀ w : ℕ, 3 ≤ w → locPressureErr A w B ≤ 1 + 2 ^ A := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (LocScore.logPower_eventually_le (A : ℝ) (a := 1 / 2) (ε := 1)
      (by norm_num) (by norm_num))
  refine ⟨max (Real.exp 1) T, ?_, ?_⟩
  · exact (by linarith [Real.add_one_le_exp 1] : 1 < Real.exp 1).trans_le (le_max_left _ _)
  intro B hB w hw
  have hBt := (le_max_right _ _).trans hB
  have hBe := (le_max_left _ _).trans hB
  have hBp : 0 < B := (Real.exp_pos _).trans_le hBe
  have hlog : 1 ≤ Real.log B := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hBe
  have hpow := hT B hBt
  rw [Real.rpow_natCast, one_mul] at hpow
  have hpow' : (1 + Real.log B) ^ A ≤ (2 : ℝ) ^ A * B ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ (2 * Real.log B) ^ A := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = (2 : ℝ) ^ A * Real.log B ^ A := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hBerr : B ^ (-(1 / 2 : ℝ)) * (1 + Real.log B) ^ A ≤ (2 : ℝ) ^ A := by
    rw [Real.rpow_neg hBp.le]
    calc
      _ ≤ (B ^ (1 / 2 : ℝ))⁻¹ * ((2 : ℝ) ^ A * B ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow' (by positivity)
      _ = _ := by field_simp
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hwinv : (w : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hwR
  have hwerr : (w : ℝ)⁻¹ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hwinv 2
  exact add_le_add hwerr hBerr

private theorem square_from_pressure (pressure : LocPressure.Stmt) : LocSquareExcess.Stmt := by
  intro n hn
  obtain ⟨A, hA⟩ := pressure n hn
  obtain ⟨C, B₀, hC, hB₀, hest⟩ := hA 1 1 zero_lt_one le_rfl
  obtain ⟨T, hT, hsmall⟩ := square_error_bound A
  refine ⟨|locPressureShape n 1| + C * (1 + 2 ^ A) + 1, max B₀ T,
    by positivity, hB₀.trans_le (le_max_left _ _), ?_⟩
  intro β p hp w _ hw B hB hlarge
  have hwpos : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hwratio : (w : ℝ) / w = 1 := div_self hwpos.ne'
  have hasp : LocAspect 1 1 w w := by simp [LocAspect]
  have h := hest β p hp w w hw hw hasp B hB ((le_max_left _ _).trans hlarge)
  rw [hwratio] at h
  have herr := hsmall B ((le_max_right _ _).trans hlarge) w hw
  have hbnd := (abs_le.mp h).2
  change _ ≤ C * locPressureErr A w B at hbnd
  linarith [mul_le_mul_of_nonneg_left herr hC.le, le_abs_self (locPressureShape n 1)]

theorem LocSquareExcess.proof_of (nodes : LocPressureNodes.Stmt) : LocSquareExcess.Stmt :=
  square_from_pressure (LocPressure.proof_of nodes)

end SigmaModel
