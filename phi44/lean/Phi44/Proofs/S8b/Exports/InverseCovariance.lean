module

public import Phi44.Proofs.S8b.Exports.WaveCurvature
import Phi44.Proofs.S8b.Exports.TransportRow

/-! The inverse-wave comparison with a transported variance error,
paper lines 2631–2640. -/

namespace Phi44.Proofs

open Matrix MeasureTheory Complex
open scoped Matrix ComplexConjugate ContDiff

/-- The expected Hessian correction and the projected generator give the
two terms in the inverse-wave variance comparison. -/
public theorem exports_inverse_covariance_error {b N : ℕ} [NeZero b] [NeZero N]
    (m : ℕ) {ν t g : ℝ} (H : TorusField N → ℝ) (hH : ContDiff ℝ ∞ H)
    (hAlias : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (hA : (refCov b m N ν t).PosDef)
    (p : TorusSite N) {E B P D : ℝ} (hE : 0 ≤ E)
    (hμ : HasGibbsDensity H) (hLp : ∀ x : TorusSite N, MemLp (fun φ => φ x) 2 (gibbsLaw H))
    (hY : MemLp (wave p) 2 (gibbsLaw H))
    (hS : ∀ x, MemLp (sitePartial x H) 2 (gibbsLaw H))
    (hHess : ∀ x y, Integrable (fun φ => hessian H φ x y) (gibbsLaw H)) :
    let J := condMean b 0 m N ν t
    let C := levelZeroCov b m N ν t
    let R := expandRemainder b m N ν t g H
    (∀ x y, Integrable (fun φ => hessian R φ x y) (gibbsLaw H)) →
    (∀ x, |(∫ φ, (J *ᵥ φ) x ^ 2 ∂gibbsLaw H) - C x x| ≤ E) →
    (∫ φ, ‖∑ x, ∑ y, conj (waveCoeff p x) * (hessian R φ x y : ℂ) * waveCoeff p y‖
      ∂gibbsLaw H) ≤ B →
    (sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave p) (generator H (wave p)))).toReal ≤ P →
    (∀ x, ∑ y, |J x y| ≤ D * (((b : ℝ) ^ m)⁻¹)) →
    ‖(((sqNorm (gibbsLaw H) (wave p)).toReal)⁻¹ : ℂ) - (convSymbol (refCov b m N ν t) p)⁻¹‖ ≤
      |3 * ν ^ 2 * g| * (E * ((b : ℝ) ^ m) ^ 2) * D ^ 2 + B + P := by
  intro J C R hR hVar hAvg hProj hRow
  let c := (convSymbol (refCov b m N ν t) p)⁻¹
  let S := (sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave p) (generator H (wave p)))).toReal
  let A := ∫ φ, ∑ x, ∑ y, conj (waveCoeff p x) * (hessian H φ x y : ℂ) * waveCoeff p y ∂gibbsLaw H
  have he : (((sqNorm (gibbsLaw H) (wave p)).toReal)⁻¹ : ℂ) = A - (S : ℂ) := by
    simpa only [A, S, mul_assoc, ofReal_inv] using exports_wave_inverse_norm hH hμ p hY hS hHess
  rw [he, sub_right_comm]
  have hW := exports_wave_curvature_error m H hH hAlias hb ho hN hν ht hA p hμ hLp hR hVar hAvg
  have hB (x : TorusSite (b ^ (m - 0) * N)) : ∑ y, |J x y| ≤ D * (((b ^ (m - 0) : ℕ) : ℝ)⁻¹) := by
    simpa only [Nat.cast_pow, Nat.sub_zero] using hRow x
  have hs := exports_transported_wave_coeff_bound J hB p
  have hs' : ∑ z, ‖∑ y, (J z y : ℂ) * waveCoeff p y‖ ^ 2 ≤ D ^ 2 * ((b : ℝ) ^ m) ^ 2 := by
    simpa only [Nat.cast_pow, Nat.sub_zero] using hs
  calc
    _ ≤ ‖A - c‖ + S := by
      have hh := norm_sub_le (A - c) (S : ℂ)
      simpa only [norm_real, Real.norm_of_nonneg (show 0 ≤ S from ENNReal.toReal_nonneg)] using hh
    _ ≤ (|3 * ν ^ 2 * g| * E * ∑ z, ‖∑ y, (J z y : ℂ) * waveCoeff p y‖ ^ 2) + B + P :=
      add_le_add hW hProj
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hs' (mul_nonneg (abs_nonneg (3 * ν ^ 2 * g)) hE)
      have hr : |3 * ν ^ 2 * g| * E * (D ^ 2 * ((b : ℝ) ^ m) ^ 2) =
          |3 * ν ^ 2 * g| * (E * ((b : ℝ) ^ m) ^ 2) * D ^ 2 := by ring
      rw [← hr]
      exact add_le_add_left (add_le_add_left h B) P

end Phi44.Proofs
