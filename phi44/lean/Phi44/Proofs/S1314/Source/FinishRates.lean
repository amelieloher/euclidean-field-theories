module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Phi44.Proofs.S1314.Source.Exponents

/-! The four decay terms in the final estimate at line 4623. -/

namespace Phi44.Proofs.Source

/-- Substitution of the rough size, the translation gain, and the
cutoff bound into the energy inequality. -/
public theorem finish_prediction_rates {b κ : ℝ} (hb : 1 ≤ b) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 16)
    {C K D : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    let F := C ^ 3 + C ^ 4 + K * C * D * b ^ κ + 2 * K * C
    0 < F ∧
    ∀ {d q g x L ℓ u : ℝ}, 0 ≤ d → 5 * d / 4 ≤ q → q ≤ 5 * d / 4 + 1 →
      0 ≤ g → 0 < x → 0 < L → ℓ = L * b ^ d → x ≤ C * L →
      let a := C * g * b ^ (-(1 - κ) * d) * x
      u / x ^ 2 ≤ ℓ⁻¹ * (a * (C * g * b ^ (-(4 * κ * d))) +
          (C * b ^ (-d)) * a * (C * g)) +
        x⁻¹ * K * g * (L * b ^ (κ * q) * (D * b ^ (-(d / 2)) * (a / ℓ)) +
          b ^ (-(1 - κ) * q) * (2 * a)) →
      u ≤ (Real.sqrt F * g * b ^ (-((1 + κ / 2) * d))) ^ 2 * x ^ 2 := by
  intro F
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨hF, ?_⟩
  intro d q g x L ℓ u hd hq hq' hg hx hL hℓ hX a hEnergy
  have hPow (z : ℝ) : 0 < b ^ z := Real.rpow_pos_of_pos hb₀ _
  have hℓ₀ : 0 < ℓ := hℓ.symm ▸ mul_pos hL (hPow _)
  have he : b ^ (-d) = (b ^ d)⁻¹ := Real.rpow_neg hb₀.le d
  have hRatio : L / ℓ = b ^ (-d) := by
    rw [hℓ, he]
    field_simp [hL.ne', (hPow d).ne']
  have hxRatio : x / ℓ ≤ C * b ^ (-d) := by
    calc
      _ ≤ C * L / ℓ := div_le_div_of_nonneg_right hX hℓ₀.le
      _ = _ := by rw [mul_div_assoc, hRatio]
  have hFirst : ℓ⁻¹ * (a * (C * g * b ^ (-(4 * κ * d)))) ≤
      C ^ 3 * g ^ 2 * b ^ (-(2 + 3 * κ) * d) := by
    have hh : b ^ (-(1 - κ) * d) * (b ^ (-(4 * κ * d)) * b ^ (-d)) =
        b ^ (-(2 + 3 * κ) * d) := by
      rw [← Real.rpow_add hb₀, ← Real.rpow_add hb₀]
      congr 1
      ring
    calc
      _ = (C ^ 2 * g ^ 2 * (b ^ (-(1 - κ) * d) * b ^ (-(4 * κ * d)))) * (x / ℓ) := by dsimp [a]; ring
      _ ≤ (C ^ 2 * g ^ 2 * (b ^ (-(1 - κ) * d) * b ^ (-(4 * κ * d)))) * (C * b ^ (-d)) :=
        mul_le_mul_of_nonneg_left hxRatio (by positivity)
      _ = _ := by rw [← hh]; ring
  have hSecond : ℓ⁻¹ * ((C * b ^ (-d)) * a * (C * g)) ≤
      C ^ 4 * g ^ 2 * b ^ (-(3 - κ) * d) := by
    calc
      _ = (C ^ 3 * g ^ 2 * (b ^ (-d) * b ^ (-(1 - κ) * d))) * (x / ℓ) := by dsimp [a]; ring
      _ ≤ (C ^ 3 * g ^ 2 * (b ^ (-d) * b ^ (-(1 - κ) * d))) * (C * b ^ (-d)) :=
        mul_le_mul_of_nonneg_left hxRatio (by positivity)
      _ = _ := by
        have hPow₂ : b ^ (-d) * (b ^ (-(1 - κ) * d) * b ^ (-d)) = b ^ (-(3 - κ) * d) := by
          rw [← Real.rpow_add hb₀, ← Real.rpow_add hb₀]
          congr 1
          ring
        rw [← hPow₂]
        ring
  have hThird : x⁻¹ * K * g * (L * b ^ (κ * q) * (D * b ^ (-(d / 2)) * (a / ℓ))) =
      K * C * D * g ^ 2 * b ^ (κ * q - (5 / 2 - κ) * d) := by
    have hh : b ^ (κ * q) * (b ^ (-(d / 2)) * (b ^ (-(1 - κ) * d) * b ^ (-d))) =
        b ^ (κ * q - (5 / 2 - κ) * d) := by
      rw [← Real.rpow_add hb₀, ← Real.rpow_add hb₀, ← Real.rpow_add hb₀]
      congr 1
      ring
    rw [← hh, ← hRatio]
    dsimp [a]
    field_simp [hx.ne', hℓ₀.ne']
  have hFourth : x⁻¹ * K * g * (b ^ (-(1 - κ) * q) * (2 * a)) =
      2 * K * C * g ^ 2 * b ^ (-(1 - κ) * (d + q)) := by
    have hh : b ^ (-(1 - κ) * q) * b ^ (-(1 - κ) * d) = b ^ (-(1 - κ) * (d + q)) := by
      rw [← Real.rpow_add hb₀]
      congr 1
      ring
    rw [← hh]
    dsimp [a]
    field_simp [hx.ne']
  obtain ⟨e₁, e₂, e₃, e₄⟩ := source_decay_exponents hb hκ hκ' hd hq hq'
  have hu : u / x ^ 2 ≤ F * g ^ 2 * b ^ (-(2 + κ) * d) := by
    rw [mul_add, mul_add] at hEnergy
    refine hEnergy.trans ((add_le_add (add_le_add
      (hFirst.trans (mul_le_mul_of_nonneg_left e₁ (by positivity)))
      (hSecond.trans (mul_le_mul_of_nonneg_left e₂ (by positivity))))
      (add_le_add (hThird.trans_le (mul_le_mul_of_nonneg_left e₃ (by positivity)))
        (hFourth.trans_le (mul_le_mul_of_nonneg_left e₄ (by positivity))))).trans_eq ?_)
    dsimp only [F]
    ring
  have hp : (b ^ (-((1 + κ / 2) * d))) ^ 2 = b ^ (-(2 + κ) * d) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb₀.le]
    congr 1
    norm_num
    ring
  rw [mul_pow, mul_pow, Real.sq_sqrt hF.le, hp]
  exact (div_le_iff₀ (sq_pos_of_pos hx)).mp hu

end Phi44.Proofs.Source
