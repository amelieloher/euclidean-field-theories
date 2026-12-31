module

public import SigmaModel.Proofs.Step.RestoreExponent.Inputs
public import SigmaModel.Proofs.Step.RestoreExponent.Anchor
public import SigmaModel.Proofs.Step.RestoreExponent.Total
public import SigmaModel.Proofs.Step.FoldSums.PolyCoefficients
public import SigmaModel.Proofs.Step.FoldSums.EnergyRows

/-! RestoreExponent: exact identity of the old and restored masked densities
(paper L2075–L2080, L2097–L2100, L2116–L2137). -/

public section

namespace SigmaModel

open Classical RestoreExponentProof

theorem RestoreExponent.proof_of (hCov : RawCovariance.Stmt)
    (hEnergy : EnergyTerms.Stmt) : RestoreExponent.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  have hAll := ForBulk.and hn₂ (hCov n Cl hn hCl) (energy_tests hEnergy n Cl hn hCl)
    (by unfold BulkMono; intros; assumption) (by unfold BulkMono; intros; assumption)
  obtain ⟨m, L₀, P₀, hU⟩ := hAll
  refine ⟨m, L₀, P₀, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, hU⟩ := hU L hL σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hU⟩ := hU W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, hU⟩ := hU Kc hKc
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, hU⟩ := hU P hP
  refine ⟨H₀, fun H hH k hk X₀ hX => ?_⟩
  have h := hU H hH k hk X₀ hX
  have hrow := FoldSums.edge_rows hCl hX
  obtain ⟨τ, N, hpoly⟩ := FoldSums.output_coefBound hCl hX
  obtain ⟨ε, κ₀, C₀, hS, hO, hSwap⟩ := hX.kernels
  intro 𝕜 _ G G' _ _ D X r δ κ w hO' e v hf R ht _ _ vol K₁ V
  obtain ⟨hc, he⟩ := h 𝕜 G G' D X r δ κ w hO'
  obtain ⟨hEL, hES⟩ := he e v hf
  have heAnchor (Y P E) (hn : Y ∉ P) : R.energyRaw Y P E = 0 := by
    by_contra hne
    have hh := hEL.supp Y P E hne
    exact hn (hh.2.1 hh.1)
  let hR : ExponentData R :=
    { covariant := ⟨fun a Y P E q => ⟨(hc.translate a Y P E q).1, rfl⟩,
        fun g hg Y P E q => ⟨(hc.square g hg Y P E q).1, rfl⟩⟩
      symmetry := hX.sym
      rawAnchor := (X₀.onPlane D).smoothOut_zero_off_anchor
      energyAnchor := heAnchor
      tests := ht
      energySlopes := hES
      rows := ⟨Cl.B, hCl.B_pos.le, fun e => (hrow e).1, fun e => (hrow e).2⟩
      coefficients := ⟨τ, N, hpoly⟩
      roots := ⟨ε, Cl.c₀, Cl.d, Cl.R, hS, hO.root'.turn, fun hs => (hSwap hs).2.2.2⟩ }
  exact strengthForm_restore R X.T' hR vol X.smoothOut K₁ V

end SigmaModel

