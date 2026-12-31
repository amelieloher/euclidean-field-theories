module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Summing local errors over the blocks

The amplitude contributes the inverse square of the coarse
torus side. Its square cancels the number of blocks when
summing either form error at line 5299.
-/

namespace Phi44.Proofs.TwoGrad

/-- The extra factors from the local resolvent error are
absorbed by the lag. Here (N⁴) is the number of blocks. -/
public theorem local_errors_summed {N u a B ρ d : ℝ} (hN : 0 < N)
    (hu : 0 < u) (hu₁ : u ≤ 1) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hρ : 0 ≤ ρ) (_hd : 0 ≤ d)
    (hρU : ρ ≤ u ^ 15) (hdU : d ≤ u ^ 14) :
    let A := a * u⁻¹ ^ 6 / N ^ 2
    let E := 30 * A / u * ρ
    N ^ 4 * E ^ 2 ≤ (30 * a) ^ 2 * u ^ 2 ∧
      N ^ 4 * (A * E + B * A ^ 2 * d) ≤ (30 + B) * a ^ 2 * u ^ 2 := by
  intro A E
  have he : N ^ 2 * E ≤ 30 * a * u ^ 8 := by
    calc
      _ = (N ^ 2 * (30 * A / u)) * ρ := by dsimp only [E]; ring
      _ ≤ (N ^ 2 * (30 * A / u)) * u ^ 15 := mul_le_mul_of_nonneg_left hρU (by positivity)
      _ = _ := by dsimp only [A]; field_simp [hu.ne', hN.ne']
  have hU₈ : u ^ 8 ≤ u := by
    calc
      _ = u * u ^ 7 := by ring
      _ ≤ u * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hu.le hu₁) hu.le
      _ = _ := mul_one _
  constructor
  · have hh := pow_le_pow_left₀ (show 0 ≤ N ^ 2 * E by dsimp only [E,A]; positivity)
      (he.trans (mul_le_mul_of_nonneg_left hU₈ (by positivity))) 2
    convert hh using 1 <;> ring
  · calc
      _ = (N ^ 2 * A) * (N ^ 2 * E) + B * (N ^ 2 * A) ^ 2 * d := by ring
      _ ≤ (N ^ 2 * A) * (30 * a * u ^ 8) + B * (N ^ 2 * A) ^ 2 * u ^ 14 :=
        add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
          (mul_le_mul_of_nonneg_left hdU (by positivity))
      _ = _ := by dsimp only [A]; field_simp [hu.ne',hN.ne']

end Phi44.Proofs.TwoGrad
