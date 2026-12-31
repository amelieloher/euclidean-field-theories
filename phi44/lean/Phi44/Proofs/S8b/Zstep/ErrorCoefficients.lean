module

public import Phi44.Defs.S8a.Growth
import Mathlib.Tactic.Linarith

/-! # The uniform error coefficient in the differentiated interpolation -/

namespace Phi44.Proofs

/-- Only the factor of the nonleading covariance contributes (K'g^2+a).
The remaining terms are bounded using (g le 1). -/
public theorem zstep_interpolation_coefficient {g K' a r ε Z C L A : ℝ}
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hK' : 1 ≤ K') (ha : 0 ≤ a)
    (hr : |r| ≤ K' * g ^ 2 + a) (hε : 0 ≤ ε) (hZ : 0 ≤ Z)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hA : 0 ≤ A) :
    let V := A * g
    let D := Z * C + L * ε
    let R := C * (|r| + K' * g ^ 2)
    let E := C * (C * A ^ 2 + 2 * C ^ 2 + L * (A ^ 2 + A))
    C * (D * V * V) + Z * (C * (C * R)) + C * (L * ε * V) ≤
      E * ((K' * g ^ 2 + a) * Z + g * ε) := by
  dsimp only
  let G := K' * g ^ 2 + a
  have hK₀ : 0 ≤ K' := zero_le_one.trans hK'
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have h₂ : g ^ 2 ≤ G := by
    have hh := le_mul_of_one_le_left (sq_nonneg g) hK'
    dsimp [G]
    linarith
  have hg₂ : g ^ 2 ≤ g := by nlinarith only [mul_le_mul_of_nonneg_right hg₁ hg]
  have hR : |r| + K' * g ^ 2 ≤ 2 * G := by
    change |r| ≤ G at hr
    dsimp only [G] at *
    linarith
  have h₁ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C * C * A ^ 2 * Z by positivity)
  have h₂' := mul_le_mul_of_nonneg_left hR (show 0 ≤ Z * C ^ 3 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hg₂ (show 0 ≤ C * L * ε * A ^ 2 by positivity)
  have h₄ : 0 ≤ C * ((C * A ^ 2 + 2 * C ^ 2) * (g * ε)) := by positivity
  have h₅ : 0 ≤ C * (L * (A ^ 2 + A) * (G * Z)) := by positivity
  dsimp only [G] at *
  nlinarith only [h₁, h₂', h₃, h₄, h₅]

end Phi44.Proofs
