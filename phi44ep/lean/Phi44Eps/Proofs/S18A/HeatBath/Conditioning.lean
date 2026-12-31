module

public import Phi44Eps.Statements.S18A.HeatBathStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.HeatBath.CondExp
import Phi44Eps.Proofs.Foundations.HeatBathForm.Mixture
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S9.Chain.Bayes

/-!
# Lemma A.2(i): the form decreases if we condition on an observation

Paper `paper/phi44eps.tex`, `l.heatbath.facts`(i), lines 9366 and 9374. The law `E_{R,h}` of the field is the mixture of the laws `E_{r,k}` over the law of `k = h_r`
(`Chain.pairLaw_swap`), and the mean of a conditional variance decreases if we condition on more (`heatBathFormOfMixture`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace IsingResponse

/-- The law of the field is the mixture of the laws given one observation. -/
private theorem cutLawTop_eq_bind {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {g : ℝ≥0∞} (hg : 0 < g) (lam : ℝ) {r : ℝ} {R : ℝ≥0∞} (hr : r ∈ chainLengths R)
    (h : TorusField N) : torusCutLawTop N ε g lam R h = (torusObsLaw N ε g lam r R h).bind (Chain.fieldKernel N ε g lam r) := by
  have hK := Chain.isMarkovKernel_fieldKernel (N := N) ε hg lam r
  have hμ : IsProbabilityMeasure (torusCutLawTop N ε g lam R h) := isProbabilityMeasure_ferroLaw hg _ _ _
  have hν := ObsEnergy.isGaussian_centredGaussian (torusWindowMatrix N ε r R)
  have hP := ObsLaws.isProbabilityMeasure_obsLaw (N := N) (ε := ε) (lam := lam) hg r R h
  have hm : Measurable fun p : TorusField N × TorusField N => (p.1, h + torusWindowMatrix N ε r R *ᵥ p.1 + p.2) :=
    (by fun_prop : Continuous fun p : TorusField N × TorusField N => (p.1, h + torusWindowMatrix N ε r R *ᵥ p.1 + p.2)).measurable
  have h1 := congrArg Measure.snd (Chain.pairLaw_swap hε hε1 hg lam hr h)
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd measurable_swap, torusObsPairLaw,
    Measure.map_map (measurable_snd.comp measurable_swap) hm] at h1
  rw [← h1]
  exact Measure.fst_prod.symm

end IsingResponse

/-- **Lemma A.2(i)** (`l.heatbath.facts`, line 9366). -/
theorem heatBathResponseConditioning : Phi44Eps.HeatBathResponse.partConditioning.Stmt := by
  intro ε hε lam N _ hlam r R h hr hrR _ F hF
  have hK := Chain.isMarkovKernel_fieldKernel (N := N) ε ENNReal.zero_lt_top lam r
  refine heatBathFormOfMixture _ _ (torusObsLaw N ε ⊤ lam r R h) (Chain.fieldKernel N ε ⊤ lam r) _ (ObsLaws.isProbabilityMeasure_obsLaw ENNReal.zero_lt_top r R h) hK
    (IsingResponse.cutLawTop_eq_bind hε.1.le hε.2 ENNReal.zero_lt_top lam ⟨hr, hrR.le⟩ h) F hF ?_
  exact HeatBath.memLp_law _ h (neg_pos.2 hlam) hF 2

end Phi44Eps.Proofs
