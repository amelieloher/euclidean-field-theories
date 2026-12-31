module

public import Phi44.Defs.S8b.Waves
public import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S8b.Exports.GradientNorm
import Phi44.Proofs.S8b.Exports.GradientPairing
import Phi44.Proofs.S8b.Exports.PredictionCoefficient
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S8b.Exports.WaveGenerator
import Phi44.Proofs.S8b.Exports.Wave

/-!
# Norms of the nonlinear prediction residual

The coefficient correction in Proposition 8.22, paper line 2677,
controls the gradient of the orthogonal residual at line 2690.
-/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal ContDiff

private theorem exports_derivEntryC_sub_linear {N : ℕ} [NeZero N] {F : TorusField N → ℂ}
    (hF : ContDiff ℝ 3 F) (L : TorusField N →L[ℝ] ℂ)
    (φ : TorusField N) (xs : Fin 3 → TorusSite N) :
    derivEntryC 3 (F - (L : TorusField N → ℂ)) φ xs = derivEntryC 3 F φ xs := by
  have hL : ContDiff ℝ 3 (L : TorusField N → ℂ) := L.contDiff
  have he : iteratedFDeriv ℝ 3 L φ = 0 := by
    ext v
    rw [iteratedFDeriv_succ_apply_right]
    have hf : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    rw [hf, iteratedFDeriv_succ_const, Pi.zero_apply, zero_apply, zero_apply, zero_apply]
  unfold derivEntryC
  rw [iteratedFDeriv_sub_apply hF.contDiffAt hL.contDiffAt, he, sub_zero]

/-- Subtracting a multiple of the wave preserves the third derivative and
changes each gradient coordinate by the corresponding wave coefficient. -/
public theorem exports_sub_wave_derivs {N : ℕ} [NeZero N] {F : TorusField N → ℂ}
    (hF : ContDiff ℝ ∞ F) (j : TorusSite N) (c : ℂ) :
    ContDiff ℝ ∞ (F - c • wave j) ∧
      (∀ φ xs, derivEntryC 3 (F - c • wave j) φ xs = derivEntryC 3 F φ xs) ∧
      ∀ φ x, partialAt (F - c • wave j) x φ = partialAt F x φ - c * waveCoeff j x := by
  let L : TorusField N →L[ℝ] ℂ :=
    ∑ x, (c * waveCoeff j x) • Complex.ofRealCLM.comp (ContinuousLinearMap.proj x)
  have he : (L : TorusField N → ℂ) = c • wave j := by
    funext φ
    simp only [L, wave, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, mul_assoc]
  refine ⟨hF.sub (he ▸ L.contDiff), ?_, fun φ x => ?_⟩
  · rw [← he]
    exact exports_derivEntryC_sub_linear (hF.of_le (by simp)) L
  · have hc : HasFDerivAt (fun ψ => c * wave j ψ) (c • fderiv ℝ (wave j) φ) φ :=
      (((exports_wave_contDiff j).differentiable (by simp) φ).hasFDerivAt).const_mul c
    have hh := ((hF.differentiable (by simp) φ).hasFDerivAt.sub hc).fderiv
    have hf : fderiv ℝ (F - c • wave j) φ = _ := hh
    simp only [partialAt, hf, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    exact congrArg (fun z => fderiv ℝ F φ (Pi.single x 1) - c * z) (exports_partialAt_wave j x φ)

/-- The zero-linear part has controlled projection coefficient and
orthogonal residual at every level. -/
public theorem exports_level_residual_bounds {N : ℕ} [NeZero N] {r K E Q R : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    {H : TorusField N → ℝ} (hH : Differentiable ℝ H) (hμ : HasGibbsDensity H)
    (j : TorusSite N) {F : TorusField N → ℂ} (hF : IsOddObservable j r 1 K F)
    (hf₀ : fderiv ℝ F 0 = 0)
    (hY : MemLp (wave j) 2 (gibbsLaw H)) (hFL : MemLp F 2 (gibbsLaw H))
    (hS : ∀ x, MemLp (sitePartial x H) 2 (gibbsLaw H))
    (hsite : ∀ x : TorusSite N, MemLp (fun φ => Real.exp (3 * |φ x|)) 2 (gibbsLaw H) ∧
      lpNorm (fun φ => Real.exp (3 * |φ x|)) 2 (gibbsLaw H) ≤ E) :
    let μ := gibbsLaw H
    let Y := wave j
    let G := generator H Y
    let U := perpPart μ Y F
    let c := l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ)
    let L := coerciveExpMass r ^ 4 * (3 * E)
    (sqNorm μ (perpPart μ Y G)).toReal ≤ R ^ 2 →
    sqNorm μ U ≤ ENNReal.ofReal ((Q * K) ^ 2) →
    ‖c‖ ≤ (L + R * Q) * K ∧ ContDiff ℝ ∞ U ∧
      sqNormField μ (classicalGrad U) ≤ ENNReal.ofReal (((4 * L + 2 * R * Q) * K) ^ 2) ∧
      ∀ φ xs, derivEntryC 3 U φ xs = derivEntryC 3 F φ xs := by
  intro μ Y G U c L hGen hProj
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨hGrad, hGradSq⟩ := exports_odd_gradient_norm hr hK hE hsite hF hf₀
  have hGL : MemLp G 2 μ := by
    have he : G = fun φ => -∑ x, (sitePartial x H φ : ℂ) * waveCoeff j x :=
      funext (exports_generator_wave H j)
    rw [he]
    exact (memLp_finsetSum _ fun x _ => ((hS x).ofReal).mul_const (waveCoeff j x)).neg
  have heG : perpPart μ Y (-G) = -perpPart μ Y G := by
    funext φ
    simp only [perpPart, l2Inner, Pi.neg_apply, mul_neg, integral_neg, neg_div, neg_mul, neg_sub,
      sub_neg_eq_add]
    ring
  have hGnorm : lpNorm (perpPart μ Y (-G)) 2 μ ≤ R := by
    rw [heG, lpNorm_neg]
    rw [exports_sqNorm_eq_lpNorm_sq (exports_memLp_perpPart hY hGL), ENNReal.toReal_ofReal (sq_nonneg _)] at hGen
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hR hGen
  have hFnorm : lpNorm U 2 μ ≤ Q * K := by
    rw [show U = perpPart μ Y F from rfl, exports_sqNorm_eq_lpNorm_sq (exports_memLp_perpPart hY hFL),
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hProj
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hProj
  have hGn : Real.sqrt (sqNormField μ (classicalGrad F)).toReal ≤ K * L := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hGradSq
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hh
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (by positivity))
  have hcoef : ‖c‖ ≤ (L + R * Q) * K := by
    refine (exports_projection_coefficient_bound hH hμ j hY hFL
      (hF.1.differentiable (by simp)) hS hGrad).trans ?_
    have h := add_le_add hGn (mul_le_mul hGnorm hFnorm lpNorm_nonneg hR)
    exact h.trans_eq (by ring)
  obtain ⟨hs, hthird, h₁⟩ := exports_sub_wave_derivs hF.1 j c
  have hU : U = F - c • Y := rfl
  refine ⟨hcoef, hU ▸ hs, ?_, hU ▸ hthird⟩
  have hder : classicalGrad U = fun φ x => classicalGrad F φ x + (-c) * classicalGrad Y φ x := by
    funext φ x
    change partialAt (F - c • wave j) x φ = partialAt F x φ + (-c) * partialAt Y x φ
    rw [h₁, exports_partialAt_wave, neg_mul, sub_eq_add_neg]
  have hYg (x : TorusSite N) : MemLp (partialAt Y x) 2 μ := by
    change MemLp (partialAt (wave j) x) 2 μ
    rw [show partialAt (wave j) x = fun _ => waveCoeff j x from
      funext (exports_partialAt_wave j x)]
    exact memLp_const _
  have hSg := exports_sqNormField_add_le (μ := μ) (classicalGrad F)
    (fun φ x => (-c) * classicalGrad Y φ x) hGrad (fun x => (hYg x).const_mul _)
  change _ ≤ 2 * sqNormField μ (classicalGrad F) +
    2 * sqNormField μ (fun φ x => (-c) * partialAt Y x φ) at hSg
  rw [exports_sqNormField_const_mul _ _ hYg, ← hder] at hSg
  change _ ≤ 2 * sqNormField μ (classicalGrad F) + 2 * (‖-c‖ₑ ^ 2 *
    sqNormField μ (classicalGrad (wave j))) at hSg
  rw [exports_sqNormField_wave (μ := μ) j, mul_one, enorm_neg] at hSg
  refine hSg.trans ?_
  have h₀ : ‖c‖ₑ ^ 2 ≤ ENNReal.ofReal (((L + R * Q) * K) ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hcoef 2)
  calc
    _ ≤ 2 * ENNReal.ofReal ((K * L) ^ 2) + 2 * ENNReal.ofReal (((L + R * Q) * K) ^ 2) := by gcongr
    _ ≤ _ := by
      simp only [← ENNReal.ofReal_ofNat (n := 2)]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [sq_nonneg (L * K), mul_nonneg (mul_nonneg hL hR) (mul_nonneg hQ (sq_nonneg K)),
        sq_nonneg (R * Q * K)]

end Phi44.Proofs
