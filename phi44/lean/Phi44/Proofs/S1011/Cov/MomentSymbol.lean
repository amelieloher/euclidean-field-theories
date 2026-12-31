module

public import Phi44.Proofs.S1011.Cov.SmoothingWave
public import Phi44.Proofs.S1011.Cov.Transition
public import Phi44.Proofs.S1011.Cov.SpinFourier

/-! Wave variances as eigenvalues of the second-moment matrices in paper line 3070. -/

namespace Phi44.Proofs

open Matrix MeasureTheory Complex
open scoped Matrix ComplexConjugate

/-- The expected squared norm of a normalized wave is its second-moment eigenvalue. -/
public theorem covariance_wave_variance_of_eigenvalue {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} {j : TorusSite N} {a : ℝ}
    (hI : ∀ x y : TorusSite N, Integrable (fun φ => φ x * φ y) μ)
    (h : covariance_complexMatrix (covariance_secondMoments μ) *ᵥ covariance_planeWave j =
      (a : ℂ) • covariance_planeWave j) :
    (∫ φ, ‖wave j φ‖ ^ 2 ∂μ) = a := by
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
  apply ofReal_injective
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

/-- Wave variances diagonalize the spin second-moment matrix by translation invariance. -/
public theorem covariance_spin_eigenvalue {N : ℕ} [NeZero N] (mass g : ℝ)
    (hI : ∀ x y : TorusSite N, Integrable (fun φ => φ x * φ y) (torusGibbs N mass g))
    (j : TorusSite N) :
    covariance_complexMatrix (covariance_secondMoments (torusGibbs N mass g)) *ᵥ covariance_planeWave j =
      ((∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g : ℝ) : ℂ) • covariance_planeWave j := by
  classical
  let S := covariance_secondMoments (torusGibbs N mass g)
  let w := covariance_planeWave j
  have hcov (x z : TorusSite N) : S x (z + x) = S z 0 := by
    change (∫ φ, φ x * φ (z + x) ∂torusGibbs N mass g) = ∫ φ, φ z * φ 0 ∂torusGibbs N mass g
    simpa only [zero_add, mul_comm] using
      covariance_torusGibbs_translate mass g x (fun φ => φ z * φ 0)
  funext x
  change (∑ y, (S x y : ℂ) * w y) = _
  rw [← (Fintype.sum_equiv (Equiv.addRight x) (fun z => (S x (z + x) : ℂ) * w (z + x))
    (fun y => (S x y : ℂ) * w y) (fun z => rfl))]
  have hadd (z : TorusSite N) : w (z + x) = w z * w x := covariance_planeWave_add j z x
  simp only [hcov, hadd, ← mul_assoc, ← Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ z, (S z 0 : ℂ) * w z) =
      ((∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g : ℝ) : ℂ) := by
    rw [covariance_spin_variance mass g hI j]
    apply Finset.sum_congr rfl
    intro z _
    exact mul_comm _ _
  rw [hsum]

end Phi44.Proofs
