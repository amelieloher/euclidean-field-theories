module

public import Phi44Eps.Statements.S15.VariationalStatements
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S15.Poincare.Gradient
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Variance.Mixture

/-!
# The law of the field as a mixture over an observation

Paper `paper/phi44eps.tex`, line 5871, from Lemma 9.7(i). For `0 < s ≤ r` the law `E_{r,h}` is the mixture of the laws `E_{s,k}` over the law of `k = h_s`. So the variance under `E_{r,h}` is the mean `meanCondCov` of the conditional
variance and the variance of the conditional mean (`condMean_facts`), and means of means are means (`integral_condMean`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Poincare

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The law `E_{r,h}` is the mixture of the laws `E_{s,k}` over the law of `k = h_s`. The kernel is a variable, so that it is not unfolded later. -/
private theorem exists_kernel (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : 0 < g) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (h : TorusField N) :
    ∃ κ : Kernel (TorusField N) (TorusField N), IsMarkovKernel κ ∧ (∀ k, κ k = torusCutLaw N ε g lam s k) ∧
      torusCutLaw N ε g lam r h = κ ∘ₘ torusObsLaw N ε g lam s (.ofReal r) h := by
  have hK := Chain.isMarkovKernel_fieldKernel (N := N) ε hg lam s
  have hP := ObsLaws.isProbabilityMeasure_obsLaw (N := N) (ε := ε) (lam := lam) hg s (.ofReal r) h
  refine ⟨Chain.fieldKernel N ε g lam s, hK, fun k => Chain.fieldKernel_apply ε g lam s k, ?_⟩
  have h1 := congrArg (Measure.map Prod.snd) (Chain.pairLaw_swap (N := N) hε hε1 hg lam (r := s) (R := .ofReal r) ⟨hs, ENNReal.ofReal_le_ofReal hsr⟩ h)
  rw [Measure.map_map measurable_snd measurable_swap] at h1
  rw [← map_fst_pairLaw s (hs.trans_le hsr) h, ← Measure.snd_compProd]
  exact h1

/-- **The variance is the mean of the conditional variance and the variance of the conditional mean**, with the integrability that is needed. -/
theorem condMean_facts (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : 0 < g) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (h : TorusField N) {F : TorusField N → ℝ} (hF : Measurable F)
    (hL : MemLp F 2 (torusCutLaw N ε g lam r h)) :
    (∀ᵐ k ∂torusObsLaw N ε g lam s (.ofReal r) h, MemLp F 2 (torusCutLaw N ε g lam s k)) ∧
      Integrable (fun k => Var[F; torusCutLaw N ε g lam s k]) (torusObsLaw N ε g lam s (.ofReal r) h) ∧
      meanCondCov N ε g lam s (.ofReal r) h F F = ∫ k, Var[F; torusCutLaw N ε g lam s k] ∂torusObsLaw N ε g lam s (.ofReal r) h ∧
      MemLp (fun k => ∫ φ, F φ ∂torusCutLaw N ε g lam s k) 2 (torusObsLaw N ε g lam s (.ofReal r) h) ∧
      ∫ k, ∫ φ, F φ ∂torusCutLaw N ε g lam s k ∂torusObsLaw N ε g lam s (.ofReal r) h = ∫ φ, F φ ∂torusCutLaw N ε g lam r h ∧
      Var[F; torusCutLaw N ε g lam r h] =
        meanCondCov N ε g lam s (.ofReal r) h F F + Var[fun k => ∫ φ, F φ ∂torusCutLaw N ε g lam s k; torusObsLaw N ε g lam s (.ofReal r) h] := by
  have hP := ObsLaws.isProbabilityMeasure_obsLaw (N := N) (ε := ε) (lam := lam) hg s (.ofReal r) h
  obtain ⟨κ, hκ, hκk, e⟩ := exists_kernel (lam := lam) hε hε1 hg hs hsr h
  have e2 : meanCondCov N ε g lam s (.ofReal r) h F F = ∫ k, Var[F; torusCutLaw N ε g lam s k] ∂torusObsLaw N ε g lam s (.ofReal r) h :=
    integral_congr_ae (ae_of_all _ fun k => covariance_self hF.aemeasurable)
  rw [e2, e]
  rw [e] at hL
  simp only [← hκk]
  obtain ⟨h1, h2⟩ := ObsVariance.total_variance hL
  exact ⟨ObsVariance.ae_memLp hL, h1, trivial, ObsVariance.memLp_mean hL, ObsVariance.integral_mean (hL.integrable one_le_two), h2⟩

/-- Means of conditional means. -/
theorem integral_condMean (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : 0 < g) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (h : TorusField N) {F : TorusField N → ℝ}
    (hF : Integrable F (torusCutLaw N ε g lam r h)) :
    Integrable (fun k => ∫ φ, F φ ∂torusCutLaw N ε g lam s k) (torusObsLaw N ε g lam s (.ofReal r) h) ∧
      ∫ k, ∫ φ, F φ ∂torusCutLaw N ε g lam s k ∂torusObsLaw N ε g lam s (.ofReal r) h = ∫ φ, F φ ∂torusCutLaw N ε g lam r h := by
  obtain ⟨κ, -, hκk, e⟩ := exists_kernel (lam := lam) hε hε1 hg hs hsr h
  rw [e] at hF ⊢
  simp only [← hκk]
  exact ⟨ObsVariance.integrable_mean hF, ObsVariance.integral_mean hF⟩

theorem meanCondCov_nonneg {s : ℝ} {R : ℝ≥0∞} {h : TorusField N} {F : TorusField N → ℝ} (hF : Measurable F) : 0 ≤ meanCondCov N ε g lam s R h F F :=
  integral_nonneg fun _ => (variance_nonneg F _).trans_eq (covariance_self hF.aemeasurable).symm

end Phi44Eps.Proofs.Poincare
