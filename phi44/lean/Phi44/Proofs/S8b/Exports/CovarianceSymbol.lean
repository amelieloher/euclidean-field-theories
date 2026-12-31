module

public import Phi44.Proofs.S1011.Cov.Transition
public import Phi44.Defs.S8b.Waves
public import Phi44.Proofs.S7.Ref.Form
import Phi44.Proofs.S1011.Cov.SmoothingWave
import Phi44.Proofs.S8b.Exports.WaveCovariance
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The wave variances of the actual Gibbs law

Translation invariance identifies the covariance symbol with the wave
variance in Proposition 8.22, paper line 2642.
-/

namespace Phi44.Proofs

open Matrix MeasureTheory Complex
open scoped Matrix ComplexConjugate ENNReal

private theorem exports_wave_variance_of_eigenvalue {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} {j : TorusSite N} {a : ℂ}
    (hI : ∀ x y : TorusSite N, Integrable (fun φ => φ x * φ y) μ)
    (h : covariance_complexMatrix (covariance_secondMoments μ) *ᵥ covariance_planeWave j =
      a • covariance_planeWave j) :
    ((∫ φ, ‖wave j φ‖ ^ 2 ∂μ : ℝ) : ℂ) = a := by
  classical
  let w := covariance_planeWave j
  let c := ((N : ℂ) ^ 4)⁻¹
  have hexp (φ : TorusField N) : ((‖wave j φ‖ ^ 2 : ℝ) : ℂ) =
      c * ∑ y, ∑ x, conj (w y) * (φ y * φ x : ℝ) * w x := by
    rw [ofReal_pow, ← mul_conj' (wave j φ), mul_comm (wave j φ)]
    have hw (x : TorusSite N) : exp (wavePhase j x * I) = w x := rfl
    simp only [wave, waveCoeff, hw, c, Finset.sum_mul, map_sum, map_mul, conj_ofReal,
      map_inv₀, map_pow, conj_natCast, Finset.mul_sum, ofReal_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hi (y x : TorusSite N) :
      Integrable (fun φ => conj (w y) * ((φ y * φ x : ℝ) : ℂ) * w x) μ :=
    ((hI y x).ofReal.const_mul _).mul_const _
  calc
    _ = ∫ φ, ((‖wave j φ‖ ^ 2 : ℝ) : ℂ) ∂μ := integral_complex_ofReal.symm
    _ = ∫ φ, c * ∑ y, ∑ x, conj (w y) * (φ y * φ x : ℝ) * w x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hexp)
    _ = c * ∑ y, conj (w y) *
        (covariance_complexMatrix (covariance_secondMoments μ) *ᵥ w) y := by
      rw [integral_const_mul, integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun x _ => hi y x))]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      rw [integral_finsetSum _ (fun x _ => hi y x), Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [integral_mul_const, integral_const_mul, integral_complex_ofReal]
      rw [mul_assoc]
      rfl
    _ = _ := by
      change c * ∑ y, conj (w y) * ((covariance_complexMatrix (covariance_secondMoments μ) *ᵥ
        covariance_planeWave j) y) = _
      rw [h]
      have hp (y : TorusSite N) : conj (w y) * ((a : ℂ) * w y) = (a : ℂ) := by
        have hn : ‖w y‖ = 1 := norm_exp_ofReal_mul_I _
        rw [mul_left_comm, mul_comm (conj (w y)), mul_conj', hn, ofReal_one, one_pow, mul_one]
      simp only [Pi.smul_apply, smul_eq_mul, ← show w = covariance_planeWave j from rfl, hp,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show Fintype.card (TorusSite N) = N ^ 4 by simp [TorusSite, ZMod.card]]
      push_cast
      have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
      dsimp only [c]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN), one_mul]


/-- The actual second-moment matrix has the wave variances as Fourier eigenvalues. -/
public theorem exports_gibbs_covariance_symbol {N : ℕ} [NeZero N]
    {H : TorusField N → ℝ} (hH : ∀ a : TorusSite N, ∀ φ : TorusField N,
      H (fun x => φ (x + a)) = H φ)
    (hL : ∀ x : TorusSite N, MemLp (fun φ => φ x) 2 (gibbsLaw H))
    (j x : TorusSite N) :
    ∑ y, (covariance_secondMoments (gibbsLaw H) x y : ℂ) * formWave j y =
      (((sqNorm (gibbsLaw H) (wave j)).toReal : ℝ) : ℂ) * formWave j x := by
  let μ := gibbsLaw H
  let S := covariance_secondMoments μ
  let w := covariance_planeWave j
  let a : ℂ := ∑ z, (S 0 z : ℂ) * w z
  have hcov (u v : TorusSite N) : (S u (v + u) : ℂ) = (S 0 v : ℂ) := by
    have hh := exports_gibbs_integral_translate H hH u (fun φ => ((φ 0 * φ v : ℝ) : ℂ))
    simp only [zero_add, integral_complex_ofReal] at hh
    exact hh
  have hEig : covariance_complexMatrix S *ᵥ w = a • w := by
    funext u
    change (∑ y, (S u y : ℂ) * w y) = a * w u
    rw [← Fintype.sum_equiv (Equiv.addRight u) (fun v => (S u (v + u) : ℂ) * w (v + u))
      (fun y => (S u y : ℂ) * w y) (fun v => rfl)]
    simp only [hcov, covariance_planeWave_add, w, ← mul_assoc, ← Finset.sum_mul, a]
  have hInt : MemLp (wave j) 2 μ := by
    unfold wave
    exact memLp_finsetSum _ fun i _ => ((hL i).ofReal).const_mul _
  have hs : (sqNorm μ (wave j)).toReal = ∫ φ, ‖wave j φ‖ ^ 2 ∂μ := by
    rw [sqNorm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hInt.aestronglyMeasurable.norm.pow 2)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have ha := exports_wave_variance_of_eigenvalue (fun u v => (hL u).integrable_mul (hL v)) hEig
  rw [← hs] at ha
  change (covariance_complexMatrix S *ᵥ w) x = _ * w x
  rw [hEig, ha]
  rfl

end Phi44.Proofs
