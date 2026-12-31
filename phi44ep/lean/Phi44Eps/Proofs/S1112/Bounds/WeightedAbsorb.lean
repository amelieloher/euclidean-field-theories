module

public import Phi44Eps.Proofs.S1112.Bounds.JumpWeights
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Absorbing the pair moments in the vertex equation

Paper lines 4489–4492. The exact coefficients are four for the square
weight and two for the inverse-square weight. The gap between these
coefficients and the dilation exponent is uniformly positive.
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Bounds

private theorem weight_jordan (D : SignedMeasure (Fin 4 → Space)) (w : (Fin 4 → Space) → ℝ≥0∞) :
    ∫⁻ z, w z ∂D.variation = (∫⁻ z, w z ∂D.toJordanDecomposition.posPart) + ∫⁻ z, w z ∂D.toJordanDecomposition.negPart := by
  rw [← D.totalVariation_eq_variation, SignedMeasure.totalVariation, lintegral_add_measure]

private theorem weighted_absorb {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hgap : 1 / 2 ≤ p - a)
    {f b : ℝ≥0∞} (hf : f ≠ ∞) (hb : b ≠ ∞)
    (h : f ≤ ENNReal.ofReal (1 / p) * (ENNReal.ofReal a * f + b)) : f ≤ 2 * b := by
  have ht : ENNReal.ofReal (1 / p) * (ENNReal.ofReal a * f + b) ≠ ∞ := by finiteness
  have hr := (ENNReal.toReal_le_toReal hf ht).mpr h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add (by finiteness) hb, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at hr
  have hh : f.toReal * p ≤ a * f.toReal + b.toReal := by
    apply (le_div_iff₀ hp).mp
    rwa [one_div, inv_mul_eq_div] at hr
  have hff : f.toReal ≤ 2 * b.toReal := by nlinarith [mul_le_mul_of_nonneg_right hgap (ENNReal.toReal_nonneg (a := f))]
  apply (ENNReal.toReal_le_toReal hf (by finiteness : 2 * b ≠ ∞)).mp
  simpa [ENNReal.toReal_mul] using hff

public theorem vertex_pair_absorb {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hpd : 2 < p)
    (hgap₁ : 1 / 2 ≤ p + 2 - 4 * a) (hgap₂ : 1 / 2 ≤ p - 2 - 2 * a)
    (R S : SignedMeasure (Fin 4 → Space)) (N : Measure Space) [IsFiniteMeasure N]
    (hN : IsEvenMeasure N) (hmass : N univ = ENNReal.ofReal a)
    (hReven : R.map (fun z => -z) = R) (hRpin : ∀ᵐ z ∂R.variation, z 0 = 0)
    (hF : ∀ q : Fin 4 → Space, ∑ i, q i = 0 → signedConfigFourier R q =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (configFourier (vertexJumpSum N R.toJordanDecomposition.posPart S.toJordanDecomposition.posPart) (fun i => t • q i) - configFourier (vertexJumpSum N R.toJordanDecomposition.negPart S.toJordanDecomposition.negPart) (fun i => t • q i)))
    (hf₁ : (∫⁻ z, pairSquare z ∂R.variation) ≠ ∞) (hf₂ : (∫⁻ z, pairInverse z ∂R.variation) ≠ ∞)
    {J B V W : ℝ≥0∞} (hJ : J ≠ ∞) (hB : B ≠ ∞) (hV : V ≠ ∞) (hW : W ≠ ∞)
    (hN₂ : ∫⁻ x, squareWeight x ∂N ≤ J) (hNinv : ∀ v : Space, ∫⁻ x, inverseSquare (v + x) ∂N ≤ B)
    (hRmass : R.variation univ ≤ V) (hS₂ : ∫⁻ z, pairSquare z ∂S.variation ≤ W) (hSinv : ∫⁻ z, pairInverse z ∂S.variation ≤ W) :
    (∫⁻ z, pairSquare z ∂R.variation) ≤ 2 * (4 * J * V + W) ∧
    (∫⁻ z, pairInverse z ∂R.variation) ≤ 2 * (2 * B * V + W) := by
  let P := vertexJumpSum N R.toJordanDecomposition.posPart S.toJordanDecomposition.posPart
  let Q := vertexJumpSum N R.toJordanDecomposition.negPart S.toJordanDecomposition.negPart
  have hP := jumpSum_finite N R.toJordanDecomposition.posPart S.toJordanDecomposition.posPart
  have hQ := jumpSum_finite N R.toJordanDecomposition.negPart S.toJordanDecomposition.negPart
  have hmassj : R.variation univ = R.toJordanDecomposition.posPart univ + R.toJordanDecomposition.negPart univ := by rw [← R.totalVariation_eq_variation, SignedMeasure.totalVariation, Measure.add_apply]
  have hplus (D : SignedMeasure (Fin 4 → Space)) := weight_jordan D pairSquare
  have hminus (D : SignedMeasure (Fin 4 → Space)) := weight_jordan D pairInverse
  refine ⟨weighted_absorb (by linarith : 0 < p + 2) (by positivity : 0 ≤ 4 * a) hgap₁ hf₁ (by finiteness) ?_, weighted_absorb (by linarith : 0 < p - 2) (by positivity : 0 ≤ 2 * a) hgap₂ hf₂ (by finiteness) ?_⟩
  · have h := scaled_flow_weight hp (by linarith : 0 < p + 2) R P Q hReven hRpin hF pairSquare pairSquare_measurable pairSquare_pin pairSquare_neg pairSquare_hom
    refine h.trans (mul_le_mul' le_rfl ?_)
    have hb := add_le_add (jumpSum_square_bound N R.toJordanDecomposition.posPart S.toJordanDecomposition.posPart hN) (jumpSum_square_bound N R.toJordanDecomposition.negPart S.toJordanDecomposition.negPart hN)
    refine hb.trans ?_
    rw [show (ENNReal.ofReal (4 * a)) = 4 * N univ by rw [hmass, ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]; norm_num]
    rw [hplus R]
    rw [hplus S] at hS₂
    rw [hmassj] at hRmass
    calc _ = 4 * N univ * ((∫⁻ z, pairSquare z ∂R.toJordanDecomposition.posPart) + ∫⁻ z, pairSquare z ∂R.toJordanDecomposition.negPart) + (4 * (∫⁻ x, squareWeight x ∂N) * (R.toJordanDecomposition.posPart univ + R.toJordanDecomposition.negPart univ) + ((∫⁻ z, pairSquare z ∂S.toJordanDecomposition.posPart) + ∫⁻ z, pairSquare z ∂S.toJordanDecomposition.negPart)) := by ring
      _ ≤ _ := add_le_add le_rfl (add_le_add (mul_le_mul' (mul_le_mul' le_rfl hN₂) hRmass) hS₂)
  · have h := scaled_flow_weight hp (by linarith : 0 < p + (-2)) R P Q hReven hRpin hF pairInverse pairInverse_measurable pairInverse_pin pairInverse_neg pairInverse_hom
    rw [show p + (-2) = p - 2 by ring] at h
    refine h.trans (mul_le_mul' le_rfl ?_)
    have hb := add_le_add (jumpSum_inverse_bound N R.toJordanDecomposition.posPart S.toJordanDecomposition.posPart hN hNinv) (jumpSum_inverse_bound N R.toJordanDecomposition.negPart S.toJordanDecomposition.negPart hN hNinv)
    refine hb.trans ?_
    rw [show (ENNReal.ofReal (2 * a)) = 2 * N univ by rw [hmass, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]; norm_num]
    rw [hminus R]
    rw [hminus S] at hSinv
    rw [hmassj] at hRmass
    calc _ = 2 * N univ * ((∫⁻ z, pairInverse z ∂R.toJordanDecomposition.posPart) + ∫⁻ z, pairInverse z ∂R.toJordanDecomposition.negPart) + (2 * B * (R.toJordanDecomposition.posPart univ + R.toJordanDecomposition.negPart univ) + ((∫⁻ z, pairInverse z ∂S.toJordanDecomposition.posPart) + ∫⁻ z, pairInverse z ∂S.toJordanDecomposition.negPart)) := by ring
      _ ≤ _ := add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl hRmass) hSinv)

end Phi44Eps.Proofs.Bounds
