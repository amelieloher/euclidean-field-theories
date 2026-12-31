module

public import KPZ.Proofs.Foundations.LinearField.Conjugacy
import KPZ.Proofs.Foundations.LinearField.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Orthogonality recovers each noise coefficient from the height. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.LinearField

variable {l : ℝ≥0∞} {N : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ}

/-- The normalized Fourier integral of the stationary height. -/
@[expose] public noncomputable def heightCoefficient (η : Mollifier) (d : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (N : ℝ) (m : Fin 2 → ℤ) (t : ℝ) (ω : Ω) : ℂ :=
  ((l.toReal ^ 2)⁻¹ : ℝ) * ∫ x in cell l,
    (stationaryHeatHeight η d N ξ t ω x : ℂ) * character (-angularFrequency l m) x

private theorem series_coefficient {f : Plane → ℝ} (hl : 0 < l) (hlt : l < ⊤)
    (Z : (Fin 2 → ℤ) → ℂ) (hZ : Summable (fun m => ‖Z m‖))
    (hf : ∀ x, HasSum (fun m => Z m * character (angularFrequency l m) x) (f x : ℂ))
    (m : Fin 2 → ℤ) :
    ((l.toReal ^ 2)⁻¹ : ℝ) * (∫ x in cell l, (f x : ℂ) * character (-angularFrequency l m) x) =
      Z m := by
  classical
  let V (n : Fin 2 → ℤ) (x : Plane) :=
    (Z n * character (angularFrequency l n) x) * character (-angularFrequency l m) x
  have hn (n : Fin 2 → ℤ) (x : Plane) : ‖V n x‖ = ‖Z n‖ := by
    simp only [V, norm_mul, norm_character, mul_one]
  have hI (n : Fin 2 → ℤ) : IntegrableOn (V n) (cell l) :=
    integrable_cell_continuous hl hlt ((continuous_const.mul (continuous_character _)).mul
      (continuous_character _))
  have hs : Summable (fun n => ∫ x in cell l, ‖V n x‖) := by
    simp_rw [hn, integral_const, smul_eq_mul]
    exact hZ.mul_left _
  have hsum (x : Plane) : (∑' n, V n x) = (f x : ℂ) * character (-angularFrequency l m) x :=
    ((hf x).mul_right _).tsum_eq
  have hint (n : Fin 2 → ℤ) : (∫ x in cell l, V n x) =
      if n = m then Z m * (l.toReal ^ 2 : ℝ) else 0 := by
    have he (x : Plane) : V n x = Z n * character (angularFrequency l (n + -m)) x := by
      rw [frequency_add, frequency_neg, character_add_left]
      exact mul_assoc _ _ _
    simp_rw [he, integral_const_mul, integral_character hl hlt, add_neg_eq_zero]
    by_cases h : n = m <;> simp [h]
  simp_rw [← hsum]
  rw [← integral_tsum_of_summable_integral_norm hI hs]
  simp_rw [hint]
  rw [tsum_ite_eq, mul_comm (Z m), ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (pow_ne_zero _ (ENNReal.toReal_pos hl.ne' hlt.ne).ne'), Complex.ofReal_one,
    one_mul]

public theorem heightCoefficient_ae [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hN : 0 < N) (t : ℝ) (m : Fin 2 → ℤ) :
    heightCoefficient η d ξ N m t =ᵐ[P]
      modeNoise η d (lt_of_lt_of_le zero_lt_one hl) hlt hN ξ m t := by
  filter_upwards [complex_height_series_ae hξ η hd hd₁ hl hlt hN t] with ω ⟨hs, hω⟩
  apply series_coefficient (lt_of_lt_of_le zero_lt_one hl) hlt _ _ hω m
  simpa only [pow_zero, one_mul] using hs 0

end KPZ.Foundations.LinearField
