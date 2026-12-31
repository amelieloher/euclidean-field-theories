module

public import Phi44.Statements.S12.SecondDerivativeLocality
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S12.Locality.Decay
import Phi44.Proofs.S12.Locality.OffBond

/-! Lemma 12.5 of the pinned paper, lines 4157–4203. -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

/-- Lemma 12.5, conditional on the one-form identity and the domains of the Gibbs laws. -/
public theorem secondDerivativeLocality_of (h1 : Phi44.OneFormIdentity.Stmt) (h2 : Phi44.FlowDomain.Stmt) :
    Phi44.SecondDerivativeLocality.Stmt := by
  obtain ⟨c, hc, hDecay⟩ := locality_decay h1 h2
  let C := max 4 (4 * (2 * (8 : ℝ) ^ 4) * (8 * (1 + 8 * (8 : ℝ) ^ 4)) ^ 2)
  have hC : (4 : ℝ) ≤ C := le_max_left _ _
  refine ⟨c, hc, C, (by norm_num : (0 : ℝ) < 4).trans_le hC, ?_⟩
  intro L _ mass g hg
  constructor
  · intro k A Z G hFam R hR
    obtain ⟨hExists, hBound⟩ := hDecay L mass g hg k A Z G hFam R hR
    refine ⟨hExists, fun U hU d d' hd hd' => (hBound U hU d d' hd hd').trans ?_⟩
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)) _)) _
  · intro f v h U hf hU d hd
    exact locality_offbond h1 h2 mass g hg hd (le_max_right _ _) f v h U hf hU

end Phi44.Proofs
