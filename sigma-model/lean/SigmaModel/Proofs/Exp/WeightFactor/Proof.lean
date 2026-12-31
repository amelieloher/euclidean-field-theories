module

public import SigmaModel.Proofs.Exp.WeightFactor.FixedStep
import SigmaModel.Proofs.Exp.Failure.Closed.FailureBound
import SigmaModel.Proofs.Exp.MatrixTerms.Closed.MatrixTerms
import SigmaModel.Proofs.Exp.TailTerms.Closed.TailTerms
import SigmaModel.Proofs.Exp.Integrands.Closed.IntegrandBounded
import SigmaModel.Proofs.Exp.MatrixDomain.Closed.RestrictedMatrixWalkDomain
import SigmaModel.Proofs.Exp.PolynomialTerms.Closed.PolynomialTerms
import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
import SigmaModel.Proofs.Exp.TransferSmooth.Closed.DensityTransferSmooth
import SigmaModel.Proofs.Exp.ResidualTerms.Closed.ResidualTerms
import SigmaModel.Proofs.Exp.LocalTerms.Closed.LocalTerms
import SigmaModel.Proofs.Exp.LocalTerms.Closed.OldLabels
import SigmaModel.Proofs.Exp.MarkedJet.Closed.MarkedJet
import SigmaModel.Proofs.Exp.TransferBound.Closed.DensityTransferBound

/-! # WeightFactorContinuity (L7073–L7078, L7080–L7092).
The comparison changes the factors while retaining the sampling law and auxiliary draws. -/

public section

namespace SigmaModel

open WeightFactor

theorem WeightFactorContinuity.proof : WeightFactorContinuity.Stmt := by
  let campaign : CampaignInputs := ⟨LargeStep.proof,LocalTerms.proof,MatrixTerms.proof,
    ResidualTerms.proof,TailTerms.proof,PolynomialTerms.proof,OldLabels.proof,
    RestrictedMatrixWalkDomain.proof,MarkedJet.proof,DensityTransferSmooth.proof,
    DensityTransferBound.proof,FailureBound.proof,IntegrandBounded.proof⟩
  intro n Cl hn hCl
  obtain ⟨md,Ld,Pd,hDensity⟩ := law_transfer_uniform
    DensityTransferSmooth.proof DensityTransferBound.proof n Cl hn hCl
  let hLaw : Uniformly n Cl (Stepwise true n (fun _ K r _ _ X =>
      ∀ C, LawTransfer X C r md K)) := ⟨0,Ld,Pd,hDensity⟩
  let inputs := campaignInputList campaign n Cl hn hCl md hLaw
  obtain ⟨powers,L₀,P₀,hInputs⟩ :=
    uniform_bundle hn LargeStep.proof (fun i => (inputs i).Q) (fun i => (inputs i).proof)
      campaignPower (campaignScale Cl)
      (fun L K W Kc _ _ _ => campaignScale_one Cl L K W Kc)
  refine ⟨L₀,P₀,fun L hL σ U a ha => ?_⟩
  obtain ⟨W₀,hW₀,hInputs⟩ := hInputs L hL σ U
  refine ⟨W₀,hW₀,fun W hW => ?_⟩
  obtain ⟨Kc₀,hKc₀,hInputs⟩ := hInputs W hW
  refine ⟨Kc₀,hKc₀,fun Kc hKc => ?_⟩
  obtain ⟨Ks,hKs,hInputs⟩ := hInputs Kc hKc
  let S := campaignScale Cl L Ks W Kc
  refine ⟨S,campaignScale_one Cl L Ks W Kc,fun J hJ P hP => ?_⟩
  obtain ⟨H₀,hH₀,hInputs⟩ := hInputs P hP
  refine ⟨H₀,hH₀,fun H hH k hk G G' _ _ g T T' C τ hτ => ?_⟩
  exact fixedStep campaign n Cl hn hCl md hLaw powers Ks hKs L σ U a W Kc P H k ha
    (hW₀.trans hW) (hKc₀.trans hKc) J hJ
    (fun X hX => hInputs H hH k hk X hX) G G' g T T' C τ hτ

end SigmaModel

