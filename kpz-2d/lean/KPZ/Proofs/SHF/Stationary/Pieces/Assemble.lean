module

public import KPZ.Proofs.SHF.Stationary.Pieces.Three

/-!
# Lemma 4.5 of the SHF paper, from the conditional-mean clause

`paper-shf/sections/04-stationary.tex:98-132`. The clauses of `KPZ.SHF.Pieces.Stmt` other than
the conditional mean in (i) are `tightness` (i), `three` (iii), `ae_heatMass_lt_top` and
`heatMass_fddTendsto` (iv). `pieces_of_condMean` assembles them, given the conditional-mean
clause for each equation of the sequence (`CondMeanClaim`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.PiecesProof

/-- The conditional-mean clause of Lemma 4.5(i), for each equation of a sequence with (e.seq). -/
@[expose] def CondMeanClaim : Prop :=
  ∀ (η : Mollifier) (S : StationarySequence η (unitLength η (thetaStar η))), IsSeq S →
    ∀ (k : ℕ) (s₀ : ℝ≥0) (g : C_c(Plane, ℝ)), (∀ x, 0 ≤ g x) →
    ∀ pcs : List (ℝ × ℝ × ℝ), IsPieceList s₀ pcs →
      (S.P k)[piecesValue (fun t => S.measure k t) (S.kernels k) s₀ pcs g |
          noiseSigma (S.ξ k) (Set.Iic (s₀ : ℝ) ×ˢ Set.univ) ⊔
            MeasurableSpace.comap (S.H k 0) inferInstance] =ᵐ[S.P k]
        fun ω => ∫ x, (∫ y, heatKernel (piecesTime pcs) (y - x) * g y) ∂(S.measure k s₀ ω)

/-- **Lemma 4.5**, given the conditional-mean clause. -/
theorem pieces_of_condMean (hcm : CondMeanClaim) : Pieces.Stmt := by
  intro η S hv hside φ hφ F s₀ hs₀ J Yk Ω _ P _ ν Z Y hZ hconv g hg0
  have hS : IsSeq S := ⟨hv, hside⟩
  refine ⟨tightness hS φ s₀ g, fun pcs hp => ?_⟩
  have h3 := three hS hs₀ hZ hconv g hg0 hp
  exact ⟨fun k => hcm η S hS (φ k) s₀ g hg0 pcs hp, h3.1, h3.2, fun b y hb =>
    ⟨ae_heatMass_lt_top hS hs₀ hconv hb y, heatMass_fddTendsto hS hs₀ hconv hb y⟩⟩

end KPZ.SHF.PiecesProof
