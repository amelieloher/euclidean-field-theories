module

public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.S12.TransferMeanSquare
public import Phi44.Statements.S12.ConditionalLinkBounds
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S12.Transfers.TunedTransfer
import Phi44.Proofs.S12.Transfers.TunedVariance
import Phi44.Proofs.S12.Transfers.TunedWeights
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Proposition 12.3, transfer of gradients

Combine the centered transfer and the two bounds at every field, using
the same rate and a common uniform constant. Paper lines 4028–4097.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

/-- Proposition 12.3 under the stated hypotheses. -/
public theorem transferOfGradients_of (h1 : Phi44.TransferMeanSquare.Stmt)
    (h2 : Phi44.ConditionalLinkBounds.Stmt) (h3 : Phi44.ConditionalChainRule.Stmt)
    (h4 : Phi44.LiftLaw.Stmt) (h5 : Phi44.BochnerIdentity.Stmt) (h6 : Phi44.BoundsAtEveryField.Stmt)
    (h7 : Phi44.BrascampLieb.Stmt) (h8 : Phi44.SchurTest.Stmt) (h9 : Phi44.TunedMass.Stmt)
    (h10 : Phi44.TransferMatrix.OneSitePotential.Stmt) (h11 : Phi44.SpinPotential.Regular.Stmt)
    (_h12 : Phi44.MixtureCoercivity.Stmt) (h13 : Phi44.ChainDomination.Stmt) (h14 : Phi44.ChainConsistency.Stmt)
    (h15 : Phi44.ReverseLinkDomain.Stmt) (h16 : Phi44.FlowDomain.Stmt) : Phi44.TransferOfGradients.Stmt := by
  have ht := Transfers.tuned_transfer h1 h3 h4 h5 h6 h9 h10 h11 h13 h14 h15 h16
  have hw := Transfers.tuned_weighted h1 h2 h6 h8 h9 h10 h11 h13 h14 h15 h16
  have hv := Transfers.tuned_variance h1 h3 h6 h7 h9 h10 h11 h13 h14 h15 h16
  have hcurv := Transfers.tuned_curvature h6 h9
  unfold TransferOfGradients.Stmt
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and ht
    (MobilityAux.tunedEventually_and hw (MobilityAux.tunedEventually_and hv hcurv)))
  intro D ⟨⟨Ct, hCt, ht⟩, ⟨c, hc, Cw, hCw, hw⟩, ⟨Cv, hCv, hv⟩, ⟨_, _, _, _, hcurv⟩⟩
  let C := max Ct (max Cw Cv)
  have htC : Ct ≤ C := le_max_left _ _
  have hwC : Cw ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hvC : Cv ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c, hc, C, hCt.trans_le htC, ?_⟩
  filter_upwards [ht, hw, hv, hcurv] with g ht hw hv hcurv
  intro T M hM Ch J hJ e d h r
  refine ⟨?_, ?_, ?_⟩
  · intro F GF hF f v hf hG
    let μ := levelLaw D.b D.Q M (T.lam M) g (e + d)
    have hgi : 0 ≤ extCoupling g (T.coup M) e :=
      ((hcurv.2.2 T M hM).2.2.1 (e + d) (by omega) e (by omega)).1.le
    have hq : 0 ≤ extCoupling g (T.coup M) e * (sqNormField μ v).toReal + (sqNorm μ hf).toReal :=
      add_nonneg (mul_nonneg hgi ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    exact (ht T M hM J hJ e d h F GF hF f v hf hG).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right htC (Real.rpow_nonneg hq _))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Real.sqrt_nonneg _))
  · intro κ _ w hw₀ hwl Mr hMr φ
    exact (hw T M hM J hJ e d h κ w hw₀ hwl Mr hMr φ).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hwC (sq_nonneg _))) _)
  · intro F GF hF φ
    exact (hv T M hM J hJ e d h F GF hF φ).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hvC (sq_nonneg _))) _)

end Phi44.Proofs
