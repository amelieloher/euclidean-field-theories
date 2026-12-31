module

public import Phi44Eps.Proofs.S1112.Rate.Bounds

/-!
# Scaling the amplitude moment at the common rate

The polynomial in the amplitude in paper line 4064 has bounded second
moment; multiplication by a deterministic error gives its contribution.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.AverageRates

theorem scaled_amplitude_sq_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : Measurable A) (hA0 : ∀ ω, 0 ≤ A ω)
    {a C K d : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hb : ∫⁻ ω, ENNReal.ofReal (A ω ^ (160 : ℝ)) ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, (ENNReal.ofReal (K * d * (1 + a + A ω) ^ 80)) ^ 2 ∂P ≤
      ENNReal.ofReal (K ^ 2 * ((2 + a) ^ 160 * (1 + C)) * d ^ 2) := by
  have hm : Measurable (fun ω => ENNReal.ofReal (((1 + a + A ω) ^ 80) ^ 2)) :=
    (((hA.const_add (1 + a)).pow_const 80).pow_const 2).ennreal_ofReal
  have he (ω : Ω) : (ENNReal.ofReal (K * d * (1 + a + A ω) ^ 80)) ^ 2 =
      ENNReal.ofReal ((K * d) ^ 2) * ENNReal.ofReal (((1 + a + A ω) ^ 80) ^ 2) := by
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [he]
  rw [lintegral_const_mul _ hm]
  refine (mul_le_mul_right (amplitude_power_sq_le hA hA0 ha hC hb) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  generalize (2 + a) ^ 160 * (1 + C) = b
  ring

end Phi44Eps.Proofs.AverageRates
