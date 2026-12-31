module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

/-!
# HistoryInverseOscillation: a supremum estimate
A bounded exit rate gives an estimate for the inverse directly from the difference equation
(P2:L2082–2087, L2163).
-/

public section

namespace SigmaModel.HistoryInverseOscillation

/-- A uniform exit bound allows the supremum to be used even when it is not attained. -/
theorem le_of_supremum_row {ι : Type*} {z q : ι → ℝ} {K Q θ : ℝ}
    (hz : BddAbove (Set.range z)) (hq : ∀ i, q i ≤ Q) (hQ : 0 ≤ Q) (hθ : θ < 1)
    (h : ∀ i, (1 + q i) * z i ≤ K + q i * (⨆ j, z j) + θ * (⨆ j, z j)) (i : ι) :
    z i ≤ K / (1 - θ) := by
  let : Nonempty ι := ⟨i⟩
  let S := ⨆ j, z j
  have hle (j : ι) : z j ≤ S := le_ciSup hz j
  have hS : S ≤ K / (1 - θ) := by
    by_contra! hbad
    have hgap : 0 < (1 - θ) * S - K := by
      have := (div_lt_iff₀ (sub_pos.mpr hθ)).mp hbad
      linarith
    let ε := ((1 - θ) * S - K) / (1 + Q)
    have hε : 0 < ε := div_pos hgap (by linarith)
    have upper (j : ι) : z j ≤ S - ε := by
      have h₁ : (1 - θ) * S - K ≤ (1 + q j) * (S - z j) := by
        have hj := h j
        change (1 + q j) * z j ≤ K + q j * S + θ * S at hj
        nlinarith
      have hq' : 1 + q j ≤ 1 + Q := by linarith [hq j]
      have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hq' (sub_nonneg.mpr (hle j)))
      have h₃ : ε ≤ S - z j := (div_le_iff₀ (by linarith)).mpr (by
        simpa only [mul_comm (S - z j)] using h₂)
      linarith
    have : S ≤ S - ε := ciSup_le upper
    linarith
  exact (hle i).trans hS

end SigmaModel.HistoryInverseOscillation
