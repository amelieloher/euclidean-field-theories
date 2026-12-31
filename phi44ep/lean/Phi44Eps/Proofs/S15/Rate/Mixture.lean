module

public import Phi44Eps.Statements.S15.VariationalStatements
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Variance.Mixture

/-!
# The law of the field as a mixture over an observation, for every base

Paper `paper/phi44eps.tex`, Lemma 9.7(i), as it is used at lines 5911–5917. For every base `(R,h)` and `0 < r ≤ R` the law of the field is the mixture of the laws `E_{r,k}` over the law of `k = h_r`. So `𝔼[var(F | h_r)]` is the integral of an
integrable function (`integrable_condVar`), means of conditional means are means (`integral_condMean_top`), and `𝔼[cov(F,G | h_r)]² ≤ 𝔼[var(F | h_r)] 𝔼[var(G | h_r)]` (`sq_meanCondCov_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.RateDependence

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam r : ℝ} {R : ℝ≥0∞}

/-- The law of the field is the mixture of the laws `E_{r,k}`. The kernel is a variable, so that it is not unfolded later. -/
private theorem exists_kernel (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : 0 < g) (hr : r ∈ chainLengths R) (h : TorusField N) :
    ∃ κ : Kernel (TorusField N) (TorusField N), IsMarkovKernel κ ∧ (∀ k, κ k = torusCutLaw N ε g lam r k) ∧
      torusCutLawTop N ε g lam R h = κ ∘ₘ torusObsLaw N ε g lam r R h := by
  have hK := Chain.isMarkovKernel_fieldKernel (N := N) ε hg lam r
  have hP := ObsLaws.isProbabilityMeasure_obsLaw (N := N) (ε := ε) (lam := lam) hg r R h
  have hG := ObsEnergy.isGaussian_centredGaussian (torusWindowMatrix N ε r R)
  refine ⟨Chain.fieldKernel N ε g lam r, hK, fun k => Chain.fieldKernel_apply ε g lam r k, ?_⟩
  have h1 := congrArg (Measure.map Prod.snd) (Chain.pairLaw_swap (N := N) hε hε1 hg lam hr h)
  rw [Measure.map_map measurable_snd measurable_swap] at h1
  have h2 : (torusObsPairLaw N ε g lam r R h).map Prod.fst = torusCutLawTop N ε g lam R h := by
    rw [torusObsPairLaw, Measure.map_map measurable_fst (by fun_prop : Continuous fun p : TorusField N × TorusField N => (p.1, h + torusWindowMatrix N ε r R *ᵥ p.1 + p.2)).measurable]
    refine Measure.map_fst_prod.trans ?_
    rw [measure_univ, one_smul]
  rw [← h2, ← Measure.snd_compProd]
  exact h1

/-- `𝔼[var(F | h_r)]` is the integral of an integrable function. -/
theorem integrable_condVar (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : 0 < g) (hr : r ∈ chainLengths R) (h : TorusField N) {F : TorusField N → ℝ} (hF : Measurable F)
    (hL : MemLp F 2 (torusCutLawTop N ε g lam R h)) :
    Integrable (fun k => Var[F; torusCutLaw N ε g lam r k]) (torusObsLaw N ε g lam r R h) ∧
      meanCondCov N ε g lam r R h F F = ∫ k, Var[F; torusCutLaw N ε g lam r k] ∂torusObsLaw N ε g lam r R h := by
  have hP := ObsLaws.isProbabilityMeasure_obsLaw (N := N) (ε := ε) (lam := lam) hg r R h
  obtain ⟨κ, hκ, hκk, e⟩ := exists_kernel (lam := lam) hε hε1 hg hr h
  refine ⟨?_, integral_congr_ae (ae_of_all _ fun k => covariance_self hF.aemeasurable)⟩
  rw [e] at hL
  simp only [← hκk]
  exact (ObsVariance.total_variance hL).1

/-- Means of conditional means are means. -/
theorem integral_condMean_top (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : 0 < g) (hr : r ∈ chainLengths R) (h : TorusField N) {F : TorusField N → ℝ} (hF : Integrable F (torusCutLawTop N ε g lam R h)) :
    Integrable (fun k => ∫ φ, F φ ∂torusCutLaw N ε g lam r k) (torusObsLaw N ε g lam r R h) ∧
      ∫ k, ∫ φ, F φ ∂torusCutLaw N ε g lam r k ∂torusObsLaw N ε g lam r R h = ∫ φ, F φ ∂torusCutLawTop N ε g lam R h := by
  obtain ⟨κ, -, hκk, e⟩ := exists_kernel (lam := lam) hε hε1 hg hr h
  rw [e] at hF ⊢
  simp only [← hκk]
  exact ⟨ObsVariance.integrable_mean hF, ObsVariance.integral_mean hF⟩

/-- **The inequality of Cauchy and Schwarz** (paper, line 5914): `𝔼[cov(F,G | h_r)]² ≤ 𝔼[var(F | h_r)] 𝔼[var(G | h_r)]`. -/
theorem sq_meanCondCov_le (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : 0 < g) (hr : r ∈ chainLengths R) (h : TorusField N) {F G : TorusField N → ℝ}
    (hF : MemLp F 2 (torusCutLawTop N ε g lam R h)) (hG : MemLp G 2 (torusCutLawTop N ε g lam R h)) :
    meanCondCov N ε g lam r R h F G ^ 2 ≤
      (∫ k, Var[F; torusCutLaw N ε g lam r k] ∂torusObsLaw N ε g lam r R h) * ∫ k, Var[G; torusCutLaw N ε g lam r k] ∂torusObsLaw N ε g lam r R h := by
  have hP := ObsLaws.isProbabilityMeasure_obsLaw (N := N) (ε := ε) (lam := lam) hg r R h
  obtain ⟨κ, hκ, hκk, e⟩ := exists_kernel (lam := lam) hε hε1 hg hr h
  rw [e] at hF hG
  simp only [meanCondCov, ← hκk]
  have iF := (ObsVariance.total_variance hF).1
  have iG := (ObsVariance.total_variance hG).1
  have iFG := (ObsVariance.total_covariance hF hG).1
  have h1 (t : ℝ) : 0 ≤ (∫ k, Var[F; κ k] ∂torusObsLaw N ε g lam r R h) * (t * t) + 2 * (∫ k, cov[F, G; κ k] ∂torusObsLaw N ε g lam r R h) * t +
      ∫ k, Var[G; κ k] ∂torusObsLaw N ε g lam r R h := by
    have h2 : (∫ k, Var[F; κ k] ∂torusObsLaw N ε g lam r R h) * (t * t) + 2 * (∫ k, cov[F, G; κ k] ∂torusObsLaw N ε g lam r R h) * t + ∫ k, Var[G; κ k] ∂torusObsLaw N ε g lam r R h =
        ∫ k, Var[t • F + G; κ k] ∂torusObsLaw N ε g lam r R h := by
      have h4 : Integrable (fun k => Var[F; κ k] * (t * t) + 2 * cov[F, G; κ k] * t) (torusObsLaw N ε g lam r R h) := (iF.mul_const _).add ((iFG.const_mul _).mul_const _)
      rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const, ← integral_add (iF.mul_const _) ((iFG.const_mul _).mul_const _), ← integral_add h4 iG]
      refine integral_congr_ae ?_
      filter_upwards [ObsVariance.ae_memLp hF, ObsVariance.ae_memLp hG] with k h5 h6
      rw [variance_add (h5.const_smul t) h6, variance_smul, covariance_smul_left]
      ring
    rw [h2]
    exact integral_nonneg fun k => variance_nonneg _ _
  have h3 := discrim_le_zero h1
  rw [discrim] at h3
  linarith only [h3]

end Phi44Eps.Proofs.RateDependence
