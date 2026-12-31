module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.ColField.Conditioning
import Phi44.Proofs.S1314.ColField.Rare
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Lemma 14.3, the corrector as a random field

The rare-event estimate and the covariance bound use a common constant
chosen before the bare coupling, as in paper lines 5186–5197.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

public theorem correctorRandomField_of
    (h1 : Corrector.Stmt) (h2 : CorrectorResponseBridge.Stmt)
    (h3 : NoiseScore.Stmt) (h4 : HResolventExistsUnique.Stmt)
    (h5 : OneFormIdentity.Stmt) (h6 : FlowExports.Stmt)
    (h7 : TunedMass.Stmt) (h8 : TransferOfGradients.Stmt)
    (h9 : ResponseUpToWavelength.Stmt) (h10 : ResponseFamily.ExistsUnique.Stmt)
    (_h11 : LiftLaw.Stmt) (_h12 : SpinsToDomain.Stmt) (h13 : LevelLawChain.Stmt)
    (_h14 : TorusLangevinExists.Stmt) (_h15 : TorusLangevinUniqueLaw.Stmt)
    (_h16 : TorusLangevinStationaryReversible.Stmt) (h17 : TransferMatrix.ExistsUnique.Stmt)
    (h18 : SpinPotential.Regular.Stmt) (h19 : ChainConsistency.Stmt)
    (_h20 : ChainDomination.Stmt) : CorrectorRandomField.Stmt := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    (ColField.corrector_rare h1 h2 h3 h4 h5 h6 h10 h13 h19)
    (ColField.corrector_covariance h2 h6 h7 h8 h9 h10 h13 h17 h18 h19))
  intro D ⟨hRare, C₂, hC₂, hCov⟩ c hc
  obtain ⟨C₁, hC₁, hRare⟩ := hRare c hc
  let C := max C₁ C₂
  have h₁ : C₁ ≤ C := le_max_left _ _
  have h₂ : C₂ ≤ C := le_max_right _ _
  refine ⟨C, hC₁.trans_le h₁, ?_⟩
  filter_upwards [hRare, hCov] with g hRare hCov
  intro T M hM
  constructor
  · intro R hR j hj E hE γ hγ hProb hDepth N GN hN
    have hh : C₁ * (1 + |Real.log γ|) * max (D.ell j) R ≤ D.ell M :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (zero_le_one.trans (hR.trans (le_max_right _ _)))).trans hDepth
    refine (hRare T M hM R hR j hj E hE γ hγ hProb hh N GN hN).trans (ENNReal.ofReal_le_ofReal ?_)
    have hl : 0 < D.ell j := pow_pos (by exact_mod_cast D.b_pos) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity))
      (Real.rpow_nonneg hγ.1.le _)
  · intro n j hnj hj x N GN hN Θ a a' hΘ ha ha' hnon
    refine (hCov T M hM n j hnj hj x N GN hN Θ a a' hΘ ha ha' hnon).trans ?_
    have hl : 0 < D.ell j := pow_pos (by exact_mod_cast D.b_pos) _
    have hb : 0 < (D.b : ℝ) := by exact_mod_cast D.b_pos
    have ha₀ : 0 ≤ a := (abs_nonneg _).trans (ha 0)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity))
      (Real.rpow_nonneg hb.le _)

end Phi44.Proofs
