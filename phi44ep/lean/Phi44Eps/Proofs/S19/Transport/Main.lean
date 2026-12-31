module

public import Phi44Eps.Statements.S19.TransportStatements
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Average
import Phi44Eps.Proofs.Foundations.PositiveHS.Main
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S19.Transport.Growth
import Phi44Eps.Proofs.S19.Transport.PairLaw

/-!
# Lemma 19.3, transport of a covariance

Paper `paper/phi44eps.tex`, `l.upper.link` (line 8113), proof lines 8127–8151. The target is `covarianceTransport`. The matrices `𝒥` are those of the formula of Helffer and Sjöstrand
(`positiveHelfferSjostrand`) for the energies of the laws of `h_r` given `h_R = h`, a family with the parameter `h`, with `Pbar = D_{r,R} G_r = 1 - 𝒮`. That theorem gives the bounds, the continuity in `(h,k)` and the
equation e.upper.resolvent. For e.upper.transport it is applied to `f(k) = E_{r,k}[F]`, whose gradient is `cov_{r,k}(φ,F)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

open Transport _root_.Phi44Eps.Proofs.DiffusionGradient

/-- **Lemma 19.3, Transport of a covariance** (`Phi44Eps.CovarianceTransport.Stmt`). -/
theorem covarianceTransport : Phi44Eps.CovarianceTransport.Stmt := by
  intro B hB
  obtain ⟨hdet, J, hJc, hJ⟩ := positiveHelfferSjostrand B.Fld (TorusSite B.N) B.D (B.D * B.G 0) B.G (blockEnergy B) (isPerturbation hB) (continuous_gradient hB)
  refine ⟨hdet, fun x y => ((hJ 0).1 0 x y).1.trans ((hJ 0).1 0 x y).2, J, hJc, fun h => ?_⟩
  obtain ⟨hb, hcov, hres⟩ := hJ h
  have hJh : Continuous (J h) := hJc.comp (continuous_const.prodMk continuous_id)
  have hf {F : B.Fld → ℝ} (hF : IsPolyC1 F) : IsPolyC1 fun k => ∫ φ, F φ ∂B.law k :=
    isPolyC1_mean hB.ferroParam (isFerromagnetic hB) hF.contDiff.continuous hF.growth
  refine ⟨hJh, fun k x y => (hb k x y).1, fun k x y => (hb k x y).2, fun v F hF => ?_, fun v F hF => ?_, ?_⟩
  · -- `⟨∂f, 𝒥v⟩` grows at most polynomially
    simp only [covariance_pairing hB hF]
    have hP := isProbabilityMeasure_obs hB h
    refine integrable_finsetSum _ fun x _ => ?_
    have h1 : HasPolyGrowth fun k => spinGradient (fun k => ∫ φ, F φ ∂B.law k) k x := growth_mono (hf hF).growth_gradient 1 fun k => by
      rw [one_mul]
      exact norm_le_pi_norm _ x
    have h2 : HasPolyGrowth fun k => (J h k *ᵥ v) x := ⟨∑ y, B.S⁻¹ x y * |v y|, 0, fun k => by
      rw [pow_zero, mul_one]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hb k x y).1]
      exact mul_le_mul_of_nonneg_right (hb k x y).2 (abs_nonneg _)⟩
    have h3 : Continuous fun k => spinGradient (fun k => ∫ φ, F φ ∂B.law k) k x := ((hf hF).contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h4 : Continuous fun k => (J h k *ᵥ v) x := (continuous_apply x).comp (hJh.matrix_mulVec continuous_const)
    have h5 : ∀ p : ℕ, Integrable (fun k : B.Fld => ‖k‖ ^ p) (B.obs h) := by
      rw [Transport.obs_eq hB]
      exact (isPerturbation hB h).energy.moments
    exact integrable_of_growth (integrable_rho_pow h5) (growth_mul h1 h2) (h3.mul h4).aestronglyMeasurable
  · simp only [covariance_pairing hB hF]
    rw [covariance_eq_obs hB h v hF, Transport.obs_eq hB, hcov v _ (hf hF)]
  · rw [Transport.obs_eq hB]
    exact hres

end Phi44Eps.Proofs
