module

public import Phi44Eps.Defs.P1a.Critical
import Phi44Eps.Proofs.Foundations.Green.Subordination
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Threshold.Cutoff
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S5.Threshold.Finite
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S7.Running.Derivative

/-!
# The critical objects are those of the paper

`CriticalObjectsWellDefined ε g` for `0 ≤ ε ≤ 1/10` and `0 < g ≤ ∞`: Proposition 5.10 of `paper/phi44eps.tex` (line 1105), the existence of the free states (line 983) and the convergence of the series of cumulants
(Lemma 5.7(ii)).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.CriticalMassFlow

/-- The conditions of rule J at the critical point. -/
theorem criticalObjectsWellDefined {ε : ℝ} {g : ℝ≥0∞} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 10) (hg : 0 < g) : CriticalObjectsWellDefined ε g := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0, h1.trans (by norm_num)⟩
  obtain ⟨f1, f2, -, f4⟩ := susceptibilityThresholdFinite ε hε g hg
  obtain ⟨d1, d2, d3, -, d5⟩ := susceptibilityThresholdDivergence ε hε g hg
  have hc (R : ℝ) (hR : 0 < R) := (susceptibilityThresholdCutoff ε hε g hg R hR).1
  have hp : IsFlowParam ε g (criticalMass ε g) := ⟨h0, h1, d1⟩
  have hs (R : ℝ) (hR : 0 < R) := shapeSeries ε g _ R hp hR (hc R hR)
  have hex (lam : ℝ) (R : ℝ≥0∞) (hl : g = ⊤ → lam < 0) (hR : 0 < R) : LatticeLawExists ε g lam (cutKernelTop ε R) 0 :=
    (freeStateLimit g _ _ ⟨hg, fun ht => neg_pos.2 (hl ht)⟩ (Limits.isInteractionKernel_cutInteraction hε lam hR)).1
  refine ⟨fun ht => neg_pos.1 (f4 ht).1, f1, f2, fun lam hl => ?_, fun lam R hl hR => ?_, fun lam hl => ⟨fun h => ?_, fun h => ?_⟩, fun R hR => ?_, hc, fun R hR n hn => ?_, ?_⟩
  · simpa [cutKernelTop] using hex lam ⊤ hl ENNReal.zero_lt_top
  · simpa [cutKernelTop, ENNReal.toReal_ofReal hR.le] using hex lam (ENNReal.ofReal R) hl (ENNReal.ofReal_pos.2 hR)
  · by_contra! hle
    exact absurd (d3 ⟨hg, fun ht => neg_pos.2 (hl ht)⟩ d1 hle) (by simpa only [d5, not_le] using h)
  · exact d2 lam ⟨hg, fun ht => neg_pos.2 (hl ht)⟩ h
  · exact (ENNReal.toReal_pos_iff.1 (hs R hR).chi_pos).1
  · obtain ⟨hnn, c, hc0, hsum⟩ := (hs R hR).shape n hn
    refine hsum.of_nonneg_of_le (fun x => hnn x.1) fun x => ?_
    exact le_mul_of_one_le_right (hnn x.1) (FlowRunning.one_le_weight hc0.le x.1)
  · exact Green.integrableOn_inv_latticeSymbol h0 (h1.trans_lt (by norm_num))

end Phi44Eps.Proofs.CriticalMassFlow
