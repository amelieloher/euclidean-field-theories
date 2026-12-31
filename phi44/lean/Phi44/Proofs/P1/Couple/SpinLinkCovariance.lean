module

public import Phi44.Proofs.P1.Couple.PrecisionSymbol
import Phi44.Proofs.P1.Couple.TorusScale
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete

/-! The inverse precision of the first link is at most (1/48), as
stated at paper line 3320. -/

namespace Phi44.Proofs

open Matrix

/-- The eigenvalues of (64 B) are at least 48. Adding the inverse spin
covariance can only improve this precision lower bound. -/
public theorem coupling_spin_link_covariance_bound {N : ℕ} [NeZero N]
    (C : Matrix (TorusSite N) (TorusSite N) ℝ) (hC : C.PosDef) :
    FormLE (C⁻¹ + (64 : ℝ) • smoothing N)⁻¹
      ((48 : ℝ)⁻¹ • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) := by
  let B := smoothing N
  let a (j : TorusSite N) : ℝ := 1 - omegaSymbol (torusMomentum j) / 64
  have hE (j x : TorusSite N) :
      ∑ y, (B x y : ℂ) * Complex.exp (wavePhase j y * Complex.I) =
        (a j : ℂ) * Complex.exp (wavePhase j x * Complex.I) :=
    congrFun (covariance_smoothing_planeWave j) x
  have ha (j : TorusSite N) : (3 / 4 : ℝ) ≤ a j := by
    dsimp only [a]
    linarith only [(coupling_torus_dispersion j).2.2]
  have hpos : (C⁻¹ + (64 : ℝ) • B).PosDef :=
    hC.inv.add (((referenceMatricesPosDef N).1).smul (by norm_num : (0 : ℝ) < 64))
  refine coupling_inverse_form_le _ hpos (by norm_num) fun v => ?_
  have hform := ((torusFourier N).2.2.2 B (fun j => (a j : ℂ)) hE).2 v
  have hreal : v ⬝ᵥ (B *ᵥ v) = (N : ℝ)⁻¹ ^ 4 *
      ∑ j : TorusSite N, a j * ‖Phi44.torusFourier (fun x => (v x : ℂ)) j‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [inv_pow, Complex.ofReal_pow] using hform
  have hp := (torusFourier N).2.2.1 (fun x => (v x : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← inv_pow] at hp
  have hs : (3 / 4 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
    rw [hreal, show v ⬝ᵥ v = ∑ x, v x ^ 2 by simp only [dotProduct, pow_two],
      hp, mul_left_comm, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (ha j) (sq_nonneg _)) (by positivity)
  have hc : 0 ≤ v ⬝ᵥ (C⁻¹ *ᵥ v) := by
    simpa only [star_trivial] using hC.inv.posSemidef.dotProduct_mulVec_nonneg v
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    dotProduct_add, smul_eq_mul]
  change 48 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C⁻¹ *ᵥ v) + 64 * (v ⬝ᵥ (B *ᵥ v))
  linarith only [hs, hc]

end Phi44.Proofs
