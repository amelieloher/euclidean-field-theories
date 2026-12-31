module

public import SigmaModel.Proofs.Stiff.ClockFamilies.Families
public import SigmaModel.Proofs.Stiff.ScalarHessianMatrix.Proof
public import SigmaModel.Proofs.Stiff.StepRegularEnergy.Proof
public import SigmaModel.Proofs.Compact.Margins.Running
public import SigmaModel.Proofs.Moves.Assembled.CompactObservationMatchedMoves
public import SigmaModel.Proofs.Moves.Assembled.CompactObservationReplacementMoves
public import SigmaModel.Proofs.Moves.SelectorNormal.Proof
public import SigmaModel.Proofs.Moves.RatioJets.Ratio
public import SigmaModel.Proofs.Moves.SupportedCounts.Closed.CompactSupportedCounts
public import SigmaModel.Proofs.Moves.NoiseCandidate.Proof
public import SigmaModel.Proofs.Moves.FineMatch.Proof
public import SigmaModel.Proofs.Ends.Assembled.CompactReplacementSelectors
public import SigmaModel.Proofs.Ends.Assembled.Closed.CompactReplacementAvailability
public import SigmaModel.Proofs.Ends.Weights.Proof
public import SigmaModel.Proofs.Ends.ObservedReplacement.Proof

/-!
# `ClockFamilies`: the rule families from given passes (P2:L1508–1536, L1651–1684, L1769)

For n = d+1 ≥ 4 the families are those of `CompactObservationMatchedMoves`; for n = 3 they are
those of `CompactObservationReplacementMoves`, with the folded plane kernel as invariant
comparison matrix. This file chooses the tests in the order of the move theorems; the families for
fixed rules are in `Families.lean`.

The constant of `StepRegularEnergy` is chosen after `M`, `M'` and before the tests. The truncation
radius and the chord level of the cutoff energy are chosen after the rate, and the penalty level δ
is chosen last.

Open input: `CompactObservationSelectors`, used for n ≥ 4 only.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel.ClockFamilies

/-- The property of the rules which `ClockFamilies.Stmt` asserts. -/
private def Goal {d : ℕ} (r : ClockRules d) : Prop :=
  r.LocalTests → r.Predictions → ∀ P : PassConstants r.t.τ, P.Positive → r.Passes P →
    ∃ K : MoveConstants, K.Positive ∧ r.Families P K

/-- The case n ≥ 4, P2:L1509–1536, L1769. -/
private theorem matched (hSH : ScalarHessianMatrix.Stmt) (hSE : StepRegularEnergy.Stmt)
    (hSel : CompactObservationSelectors.Stmt) (d : ℕ) (hd : 3 ≤ d) (φ : ℝ → ℝ)
    (hφ : IsBump φ) : ForLocalTests d φ Goal := by
  intro pen cut a₂ _ c B aPred cK csp η hc hB haP _ hcsp hη
  refine ⟨1, one_pos, fun ε _ _ => ?_⟩
  refine ⟨1000001, by norm_num, fun L hL _ _ M M' p Cc ac hM hM' _ _ _ => ?_⟩
  refine ⟨1, 1, one_pos, one_pos, fun hh kpen _ _ _ => ?_⟩
  obtain ⟨C, hC, hE⟩ := hSE (d+1) (by omega) M M' B csp hM hM' hB hcsp
  obtain ⟨ζ₀, τ₀, hζ₀, hζ₁, hτ₀, hτ₁, H⟩ :=
    CompactObservationMatchedMoves.proof_of CompactSelectorNormalization.proof
      CompactPassRatioJets.proof CompactSupportedCounts.proof CompactRunningMeans.proof hSel
      (d+1) (by omega) φ hφ L (by omega) C csp (min c aPred) B csp η
      (zero_lt_one.trans_le hC) hcsp (lt_min hc haP) hB hcsp hη pen
  refine ⟨ζ₀, τ₀, hζ₀, hζ₁, hτ₀, hτ₁, fun ζ τ hζ hζ' hτ hτ' => ?_⟩
  refine ⟨τ/64, by positivity, fun ν hν hν' => ?_⟩
  obtain ⟨T₀, hT₀, H⟩ := H ζ τ hζ hζ' hτ hτ' ν hν (by linarith only [hν', hτ])
  refine ⟨T₀, hT₀, fun T hT hT' => ?_⟩
  obtain ⟨ω₀, hω₀, hω₁, H⟩ := H T hT hT'
  refine ⟨ω₀, hω₀, hω₁, fun ω hω hω' => ?_⟩
  obtain ⟨δ₀, hδ₀, H⟩ := H ω hω hω'
  refine ⟨1, one_pos, fun σ _ _ => ?_⟩
  obtain ⟨r₁, u₁, hu₁, htr⟩ := exists_moveTruncation T ω hT hω (hω'.trans_lt hω₁)
  refine ⟨r₁, u₁, hu₁, fun rcut u hrc _ huu a₃ _ => ⟨0, fun mesh _ S _ => ?_⟩⟩
  refine ⟨δ₀, hδ₀, fun δ _ hδ r hrφ htv hpen _ _ _ hrc' hrB hraP _ hrcsp hrη _ hrL hrM hrM' _
    _ _ _ _ hrζ hrτ hrν hrT hrω _ hrrc hru _ hrδ _ hsize => ?_⟩
  subst hrφ hrc' hrB hraP hrcsp hrη hrL hrM hrM' hrζ hrτ hrν hrT hrω hrrc hru hrδ
  intro hloc hpred P hP hpass
  refine families_matched hd hSH r hsize hloc hpred P hpass hC hE
    (fun R hR _ => htr r.t htv rfl rfl hrc huu (d+1) R (by omega) hR) ?_
  exact H r.t htv hpen rfl rfl rfl rfl rfl hδ P.cτ P.cm r.s₀ P.k₀ P.Cpass hP.2.2.2.2.2

/-- The case n = 3, P2:L1508–1526, L1651–1684. -/
private theorem replacement (hSH : ScalarHessianMatrix.Stmt) (hSE : StepRegularEnergy.Stmt)
    (φ : ℝ → ℝ) (hφ : IsBump φ) : ForLocalTests 2 φ Goal := by
  intro pen cut a₂ _ c B aPred cK csp η hc hB haP _ hcsp hη
  obtain ⟨ε₀, hε₀, H⟩ :=
    CompactObservationReplacementMoves.proof_of CompactSelectorNormalization.proof
      CompactPassRatioJets.proof CompactSupportedCounts.proof CompactRunningMeans.proof
      (CompactReplacementSelectors.proof_of CompactReplacementAvailability.proof
        CompactReplacementWeights.proof CompactObservedReplacement.proof
        CompactNoiseCandidate.proof CompactFineMatch.proof)
      φ hφ (min c aPred) B csp (lt_min hc haP) hB hcsp
  refine ⟨ε₀, hε₀, fun ε _ hεε => ?_⟩
  refine ⟨1000001, by norm_num, fun L hL _ _ M M' p Cc ac hM hM' _ _ _ => ?_⟩
  refine ⟨1, 1, one_pos, one_pos, fun hh kpen _ _ _ => ?_⟩
  obtain ⟨C, hC, hE⟩ := hSE (2+1) le_rfl M M' B csp hM hM' hB hcsp
  obtain ⟨ζ₀, τ₀, hζ₀, hζ₁, hτ₀, hτ₁, H⟩ :=
    H L (by omega) C csp η (zero_lt_one.trans_le hC) hcsp hη pen
  refine ⟨ζ₀, τ₀, hζ₀, hζ₁, hτ₀, hτ₁, fun ζ τ hζ hζ' hτ hτ' => ?_⟩
  refine ⟨τ/64, by positivity, fun ν hν hν' => ?_⟩
  obtain ⟨T₀, hT₀, H⟩ := H ζ τ hζ hζ' hτ hτ' ν hν (by linarith only [hν', hτ])
  refine ⟨T₀, hT₀, fun T hT hT' => ?_⟩
  obtain ⟨ω₀, hω₀, hω₁, H⟩ := H T hT hT'
  refine ⟨ω₀, hω₀, hω₁, fun ω hω hω' => ?_⟩
  refine ⟨1, one_pos, fun σ _ _ => ?_⟩
  obtain ⟨r₁, u₁, hu₁, htr⟩ := exists_moveTruncation T ω hT hω (hω'.trans_lt hω₁)
  refine ⟨r₁, u₁, hu₁, fun rcut u hrc _ huu a₃ _ => ⟨0, fun mesh _ S hS => ?_⟩⟩
  obtain ⟨δ₀, hδ₀, H⟩ := H ω hω hω' S 1 hS
  refine ⟨δ₀, hδ₀, fun δ _ hδ r hrφ htv hpen _ _ _ hrc' hrB hraP _ hrcsp hrη hrε hrL hrM hrM'
    _ _ _ _ _ hrζ hrτ hrν hrT hrω _ hrrc hru _ hrδ hs₀ hsize => ?_⟩
  subst hrφ hrc' hrB hraP hrcsp hrη hrε hrL hrM hrM' hrζ hrτ hrν hrT hrω hrrc hru hrδ
  intro hloc hpred P hP hpass
  refine families_replacement hSH r hsize hloc hpred P hpass hC hεε hE
    (fun R hR _ => htr r.t htv rfl rfl hrc huu (2+1) R le_rfl hR) ?_
  exact H r.t htv hpen rfl rfl rfl rfl rfl hδ P.cτ P.cm r.s₀ P.k₀ P.Cpass
    (by rwa [pow_one]) hP.2.2.2.2.2

end SigmaModel.ClockFamilies

namespace SigmaModel

/-- The rule families from given passes, P2:L1508–1536, L1651–1684, L1769, from the selectors
of the observation stage for n ≥ 4. -/
theorem ClockFamilies.proof_of (hSel : CompactObservationSelectors.Stmt) :
    ClockFamilies.Stmt := by
  intro d hd φ hφ
  rcases hd.eq_or_lt with rfl | h
  · exact ClockFamilies.replacement ScalarHessianMatrix.proof StepRegularEnergy.proof φ hφ
  · exact ClockFamilies.matched ScalarHessianMatrix.proof StepRegularEnergy.proof hSel d h φ hφ

end SigmaModel
