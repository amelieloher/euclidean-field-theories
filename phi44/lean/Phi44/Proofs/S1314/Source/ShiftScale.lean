module

public import Phi44.Proofs.S1314.Source.QuarterShift
import Phi44.Proofs.S1314.TwoGrad.LagRatios
import Mathlib.Analysis.Real.Pi.Bounds

/-! Scale comparisons for the quarter-wavelength shift at line 4605. -/

namespace Phi44.Proofs.Source

/-- Beyond the first successor of the wavelength level the axial
shift fits inside one block, and its relative width is bounded by
a fixed multiple of the inverse scale separation. -/
public theorem quarterShift_at_level {N b : ℕ} [NeZero N] (hb : 5 ≤ b) {p : TorusSite N} (hp : p ≠ 0)
    (j : ℕ) :
    let i := momentumLevel b (momNorm p)
    i + 2 ≤ j →
      ∃ (l : Fin 4) (m : ℕ), 0 < m ∧ m ≤ b ^ j ∧
        (m : ℝ) / (b : ℝ) ^ j ≤ (5 * (b : ℝ)) * (b : ℝ) ^ (-((j : ℝ) - i)) ∧
        1 ≤ ‖1 - formWave p (m • unitSite l)‖ := by
  intro i hj
  obtain ⟨l, m, hm, hM, hphase⟩ := exists_quarterShift (b := b) (by omega) hp
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h₅ : (5 : ℝ) ≤ b := by exact_mod_cast hb
  have hi : i ≤ j := by omega
  have hπ : Real.pi + 1 ≤ 5 := by linarith only [Real.pi_lt_four]
  have hsmall : (m : ℝ) ≤ 5 * (b : ℝ) * (b : ℝ) ^ i :=
    hM.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ hb₀.le) (pow_nonneg hb₀.le _))
  have hreal : (m : ℝ) ≤ (b : ℝ) ^ j := by
    refine hsmall.trans ?_
    have h₁ : 5 * (b : ℝ) * (b : ℝ) ^ i ≤ (b : ℝ) ^ (i + 2) := by
      rw [pow_add, pow_two]
      calc
        _ ≤ ((b : ℝ) * (b : ℝ)) * (b : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₅ hb₀.le) (pow_nonneg hb₀.le _)
        _ = _ := by ring
    exact h₁.trans (pow_right_mono₀ (by linarith only [h₅]) hj)
  have hq : (b : ℝ) ^ i / (b : ℝ) ^ j = (b : ℝ) ^ (-((j : ℝ) - i)) := by
    rw [← Nat.cast_sub hi]
    exact TwoGrad.length_ratio hb₀ (Nat.add_sub_of_le hi)
  refine ⟨l, m, hm, ?_, ?_, hphase⟩
  · exact_mod_cast hreal
  · refine (div_le_div_of_nonneg_right hsmall (pow_nonneg hb₀.le _)).trans_eq ?_
    rw [mul_div_assoc, hq]

end Phi44.Proofs.Source
