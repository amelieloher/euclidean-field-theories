module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Combining the sixth-order energy and polynomial budgets (L2086–L2095). -/

public section

namespace SigmaModel.ModelTaylorAux

@[expose] noncomputable def modelConstant (Ce Cp D K : ℝ) : ℝ :=
  2 * K * (Ce * (2 * (1 + K ^ 2)) * D ^ 6 + Ce * (2 * K ^ 2)) +
    K * Ce * (2 * (1 + K ^ 2)) * D ^ 4 + Cp * (K ^ 2 + K) * 1056 ^ 12

/-- The individual sixth-order remainders fit one fixed polynomial of the window scale. -/
theorem combined_budget {Ce Cp D K g W B Te Tp : ℝ}
    (hCe : 0 ≤ Ce) (hCp : 0 ≤ Cp) (_hD : 0 ≤ D) (hK : 0 ≤ K)
    (_hg : 0 ≤ g) (hW : 1 ≤ W) (hB : 0 ≤ B) (hB₁ : B ≤ 1)
    (hB₂ : B ≤ D * g * W ^ 9) (_hTe : 0 ≤ Te) (hTe' : Te ≤ g ^ 6)
    (_hTp : 0 ≤ Tp) (hTp' : Tp ≤ g ^ 6) :
    2 * K * (Ce * (2 * (1 + K ^ 2)) * B ^ 6 + Ce * (2 * K ^ 2 * Te) * B ^ 2) +
      (K * g ^ 2) * (Ce * (2 * (1 + K ^ 2)) * B ^ 4) +
      Cp * (K ^ 2 * g ^ 6 + K * Tp) * (1056 * W ^ 9) ^ 12 ≤
    modelConstant Ce Cp D K * g ^ 6 * W ^ 108 := by
  have hW₀ := zero_le_one.trans hW
  have hB6 : B ^ 6 ≤ D ^ 6 * g ^ 6 * W ^ 108 := by
    calc
      _ ≤ (D * g * W ^ 9) ^ 6 := pow_le_pow_left₀ hB hB₂ _
      _ = D ^ 6 * g ^ 6 * W ^ 54 := by rw [mul_pow, mul_pow, ← pow_mul]
      _ ≤ _ := by gcongr; norm_num
  have hB4 : g ^ 2 * B ^ 4 ≤ D ^ 4 * g ^ 6 * W ^ 108 := by
    calc
      _ ≤ g ^ 2 * (D * g * W ^ 9) ^ 4 := by gcongr
      _ = D ^ 4 * g ^ 6 * W ^ 36 := by rw [mul_pow, mul_pow, ← pow_mul]; norm_num; ring
      _ ≤ _ := by gcongr; norm_num
  have hTail : Te * B ^ 2 ≤ g ^ 6 * W ^ 108 := by
    calc
      _ ≤ g ^ 6 * 1 := mul_le_mul hTe' (by simpa using pow_le_pow_left₀ hB hB₁ 2)
        (by positivity) (by positivity)
      _ ≤ _ := by
        gcongr
        exact one_le_pow₀ hW
  have h₁ : Ce * (2 * (1 + K ^ 2)) * B ^ 6 + Ce * (2 * K ^ 2 * Te) * B ^ 2 ≤
      (Ce * (2 * (1 + K ^ 2)) * D ^ 6 + Ce * (2 * K ^ 2)) * g ^ 6 * W ^ 108 := by
    rw [show Ce * (2 * K ^ 2 * Te) * B ^ 2 =
      Ce * (2 * K ^ 2) * (Te * B ^ 2) by ring]
    calc
      _ ≤ Ce * (2 * (1 + K ^ 2)) * (D ^ 6 * g ^ 6 * W ^ 108) +
          Ce * (2 * K ^ 2) * (g ^ 6 * W ^ 108) := by gcongr
      _ = _ := by ring
  have h₂ : (K * g ^ 2) * (Ce * (2 * (1 + K ^ 2)) * B ^ 4) ≤
      (K * Ce * (2 * (1 + K ^ 2)) * D ^ 4) * g ^ 6 * W ^ 108 := by
    rw [show (K * g ^ 2) * (Ce * (2 * (1 + K ^ 2)) * B ^ 4) =
      K * Ce * (2 * (1 + K ^ 2)) * (g ^ 2 * B ^ 4) by ring]
    calc
      _ ≤ K * Ce * (2 * (1 + K ^ 2)) * (D ^ 4 * g ^ 6 * W ^ 108) := by gcongr
      _ = _ := by ring
  have h₃ : Cp * (K ^ 2 * g ^ 6 + K * Tp) * (1056 * W ^ 9) ^ 12 ≤
      (Cp * (K ^ 2 + K) * 1056 ^ 12) * g ^ 6 * W ^ 108 := by
    have he : (1056 * W ^ 9) ^ 12 = 1056 ^ 12 * W ^ 108 := by
      rw [mul_pow, ← pow_mul]
    rw [he]
    calc
      _ ≤ Cp * (K ^ 2 * g ^ 6 + K * g ^ 6) * (1056 ^ 12 * W ^ 108) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 2 * K * ((Ce * (2 * (1 + K ^ 2)) * D ^ 6 + Ce * (2 * K ^ 2)) * g ^ 6 * W ^ 108) +
        (K * Ce * (2 * (1 + K ^ 2)) * D ^ 4) * g ^ 6 * W ^ 108 +
        (Cp * (K ^ 2 + K) * 1056 ^ 12) * g ^ 6 * W ^ 108 := by gcongr
    _ = _ := by unfold modelConstant; ring

end SigmaModel.ModelTaylorAux

