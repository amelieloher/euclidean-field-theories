module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity

/-! # Constants used in the two estimates at the end of the differentiated step -/

namespace Phi44.Proofs

/-- The factor in the remainder bound. Its parameters are all fixed before
the derivative-window size is chosen. -/
@[expose] public noncomputable def zstepRemainderFactor (ρ V A C C_A C₃ K Wₜ : ℝ) : ℝ :=
  let W := (2 * (1 - Real.exp (-(ρ / 2)))⁻¹) ^ 4
  let W₂ := (2 * (1 - Real.exp (-ρ))⁻¹) ^ 4
  let WF := 1 + 2 * W * (1 + W * (2 * Real.exp (V / 2)))
  let LF := 1 + WF + 2 * W * WF
  let CE := C * (C * C_A ^ 2 + 2 * C ^ 2 + LF * (C_A ^ 2 + C_A))
  let CF := C ^ 3
  let AG := 2 * Real.exp (V / 2) * W₂
  let EC := (1 + AG) * CE
  let FC := (1 + AG) * CF
  let MM := (4 * V + 2 * Real.exp (2 * V)) * W₂ ^ 2
  let DZ := FC + EC * (1 + A)
  let YE := EC + (C₃ + EC) * MM
  let YZ := EC * (1 + A) + DZ * MM + K
  1 + EC + DZ + (YE + YZ + FC) * (W ^ 2 * (1 + 9 * Wₜ))

/-- The constant in the mass-total estimate. The stiffness shift and the
derivative-window size enter this constant. -/
@[expose] public noncomputable def zstepRatioFactor (ρ V A C C_A C₃ K K' Dν : ℝ) : ℝ :=
  let W := (2 * (1 - Real.exp (-(ρ / 2)))⁻¹) ^ 4
  let W₂ := (2 * (1 - Real.exp (-ρ))⁻¹) ^ 4
  let WF := 1 + 2 * W * (1 + W * (2 * Real.exp (V / 2)))
  let LF := 1 + WF + 2 * W * WF
  let CE := C * (C * C_A ^ 2 + 2 * C ^ 2 + LF * (C_A ^ 2 + C_A))
  let CF := C ^ 3
  let AG := 2 * Real.exp (V / 2) * W₂
  let EC := (1 + AG) * CE
  let FC := (1 + AG) * CF
  let MM := (4 * V + 2 * Real.exp (2 * V)) * W₂ ^ 2
  let DZ := FC + EC * (1 + A)
  let YE := EC + (C₃ + EC) * MM
  9 * W ^ 2 * (YE + EC * (K' + 1) + (DZ * MM + K) * Dν)

/-- Positivity of the uniform remainder factor. -/
public theorem zstep_remainder_factor_pos {ρ V A C C_A C₃ K Wₜ : ℝ}
    (hV : 0 ≤ V) (hA : 0 ≤ A) (hC : 0 ≤ C) (hCA : 0 ≤ C_A)
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K) (hWₜ : 0 ≤ Wₜ) :
    0 < zstepRemainderFactor ρ V A C C_A C₃ K Wₜ := by
  unfold zstepRemainderFactor
  dsimp only
  positivity

/-- Nonnegativity of the mass-total bound. -/
public theorem zstep_ratio_factor_nonneg {ρ V A C C_A C₃ K K' Dν : ℝ}
    (hV : 0 ≤ V) (hA : 0 ≤ A) (hC : 0 ≤ C) (hCA : 0 ≤ C_A)
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hDν : 0 ≤ Dν) :
    0 ≤ zstepRatioFactor ρ V A C C_A C₃ K K' Dν := by
  unfold zstepRatioFactor
  dsimp only
  positivity

end Phi44.Proofs
