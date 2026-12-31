module

public import Phi44Eps.Statements.S9.ChainStatements
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S9.ChainEquation.Additive
import Phi44Eps.Proofs.S9.ChainEquation.Future
import Phi44Eps.Proofs.S9.ChainEquation.Observed
import Phi44Eps.Proofs.S9.ChainEquation.Shift
import Phi44Eps.Proofs.S9.ChainEquation.SiteNoise
import Phi44Eps.Proofs.S9.ChainEquation.Unique

/-!
# The equation of the chain: Lemma 9.7(iii)

Paper `paper/phi44eps.tex`, `l.src.chain` (line 2961), e.src.sde (line 2975), proof lines 2993–2997. The target is `observationChainEquation`.

With `σ_t = (α d_r K_r)^{1/2}`, `A_t = σ_t⁻¹` and `N_t = h_r - h_s - ∫₀ᵗ α d K m(h)` the Brownian motion is `B = ∫ A dN`. It is an additive noise with the covariance `1` for the
filtration of the observations (`Shift.lean`), so it is a white noise and its increments after the time `t` are independent of the observations up to that time. All integrals are
integrals by parts along single paths, and `∫ σ dB = N`, which is the equation.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs

namespace ChainEquation

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam s : ℝ}

/-- `A_t S_t A_tᵀ = 1`: the matrices are symmetric, since the heat kernel is even. -/
private theorem inverse_rate_inverse (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hs : 0 < s) (t : ℝ) :
    inverseMatrix N ε s t * rateMatrix N ε s t * (inverseMatrix N ε s t).transpose = 1 := by
  have h1 : (inverseMatrix N ε s t).transpose = inverseMatrix N ε s t := by
    ext x y
    rw [Matrix.transpose_apply, inverseMatrix, ← neg_sub x y]
    exact congrArg (_ * ·) ((torusFourier N).2.2.2.2.2.1 (fun u => Real.exp (-(-((s * Real.exp (-t)) ^ 2 / 2)) * u)) _)
  rw [h1, inverse_mul_rate hε hε1 hs, noise_mul_inverse hε hε1 hs]

/-- The drift of the chain is `α d K m`. -/
private theorem rate_mulVec (u : ℝ) (k : TorusField N) (x : TorusSite N) :
    (rateMatrix N ε s u *ᵥ fieldMean (torusCutLaw N ε g lam (s * Real.exp (-u)) k)) x = chainDrift N ε g lam (s * Real.exp (-u)) k x := by
  simp only [Matrix.mulVec, dotProduct, rateMatrix, chainDrift, Finset.mul_sum, mul_assoc]

/-- `∫ a dF` depends only on the values of `F` at the times in `[0,t]`. -/
private theorem pathIntegral_congr {X : Type} [Fintype X] {a : ℝ → Matrix X X ℝ} {F G : ℝ → X → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ u ∈ Icc 0 t, F u = G u) (x : X) :
    pathIntegral a F t x = pathIntegral a G t x := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h t ⟨ht, le_rfl⟩]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le ht] at hu
  simp only [h u hu]

end ChainEquation

open ChainEquation in
/-- **Lemma 9.7(iii), the equation of the chain** (`Phi44Eps.ObservationChain.partEquation.Stmt`). -/
theorem observationChainEquation : Phi44Eps.ObservationChain.partEquation.Stmt := by
  intro N _ ε g lam R h hε hε1 hg hb Ω _ P φ H hch s hs
  have hP := hch.isProbabilityMeasure
  obtain ⟨E, hEm, hE, hEc⟩ := exists_goodEvent hch
  obtain ⟨K, hK⟩ := residual_moment hε hε1 hg hb hch hs hE
  have hS := continuous_rate (N := N) (ε := ε) hs.1
  have hσ := contDiff_noise (N := N) hε hε1 hs.1
  have hA := contDiff_inverse (N := N) hε hε1 hs.1
  let M := noiseMotion N ε R h φ H s E
  let ψ := residual N ε g lam φ H s E
  let Z (ω : Ω) (t : ℝ) (x : TorusSite N) : ℝ := M t ω x + ∫ u in (0 : ℝ)..t, (rateMatrix N ε s u *ᵥ ψ u ω) x
  let B (t : ℝ) (ω : Ω) : TorusField N := pathIntegral (inverseMatrix N ε s) (Z ω) t
  have hψ (ω : Ω) : Continuous fun t => ψ t ω := continuous_const.sub (continuous_obsMean hε hε1 hg hs hEc ω)
  have hMc (ω : Ω) : Continuous fun t => M t ω := continuous_noiseMotion hs hEc ω
  have hB (T : ℝ) (hT : 0 ≤ T) : IsAdditiveNoise (obsFiltration P H R hs.1) (fun _ => 1) T B P :=
    additive_of_conditional hS (fun x y => (hσ x y).continuous) hA (inverse_mul_rate hε hε1 hs.1) hMc hψ (measurable_residual hε hε1 hg hch hs hEm) (obsFiltration_le hs.1)
      hK (fun t ht y => condExp_residual hε hε1 hg hb hch hs hE ht y) (measurable_shifted hε hε1 hg hch hs hEm hE hEc) hT
      (additive_of_motion (isGaussianMotion_noise hε hε1 hch hs hEm hE hEc) hS hA (inverse_rate_inverse hε hε1 hs.1) noiseMotion_zero
        (fun t ht => noise_adapted hch hs hEm hE ht) (fun u hu => indep_noise hch hs hEm hE hu) T)
  refine ⟨fun x t ω => B t ω x, isSiteNoise_of_additive hB, ?_, fun t => indepFun_future hB t (obsPath_adapted hch hs.1 t)⟩
  filter_upwards [hE] with ω hω
  refine (isChainPath_iff hε hε1 hg hs.1).2 ⟨continuousOn_obs hε hε1 hs hEc hω, fun t ht x => ?_⟩
  have hZc : Continuous (Z ω) := (hMc ω).add (continuous_pi fun x =>
    continuous_primitive (continuous_finsetSum _ fun y _ => (hS x y).mul ((continuous_apply y).comp (hψ ω))) 0)
  have h1 : smoothStochasticIntegral (chainNoiseMatrix N ε s) (noisePath (fun x (t : ℝ≥0) ω => B t ω x) ω) t x = Z ω t x := by
    rw [smoothStochasticIntegral_eq _ fun y => congrFun ((hB 0 le_rfl).zero ω) y, ← pathIntegral_inverse hσ hA (noise_mul_inverse hε hε1 hs.1) hZc t x]
    refine pathIntegral_congr ht (fun u hu => ?_) x
    funext y
    change B (u.toNNReal : ℝ) ω y = _
    rw [Real.coe_toNNReal u hu.1]
  have h2 : ∫ u in (0 : ℝ)..t, (rateMatrix N ε s u *ᵥ obsMean N ε g lam H s E u ω) x =
      ∫ u in (0 : ℝ)..t, chainDrift N ε g lam (s * Real.exp (-u)) (H (s * Real.exp (-u)) ω) x := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht] at hu
    simp only [obsMean, indicator_of_mem hω, lengthAt_of_nonneg hu.1]
    exact rate_mulVec u _ x
  have h3 : Z ω t x = H (s * Real.exp (-t)) ω x - H s ω x - ∫ u in (0 : ℝ)..t, chainDrift N ε g lam (s * Real.exp (-u)) (H (s * Real.exp (-u)) ω) x :=
    (shifted_eq hε hε1 hg hs hEc hω t ht x).trans (by rw [h2])
  rw [h1, h3]
  ring

end Phi44Eps.Proofs
