module

public import KPZ.Statements.SHF.Transfer
public import KPZ.Proofs.SHF.Transfer.Sequence
import KPZ.Proofs.SHF.Transfer.Tails
import KPZ.Proofs.SHF.Transfer.Growth
import KPZ.Proofs.SHF.Transfer.BoxLimit

/-!
# Proposition 2.4 of the SHF paper: assembly

Source: `paper-shf/sections/02-setting.tex:176-197` (Proposition 2.4 `p.transfer`), proof at
`02-setting.tex:199-213`.

* `KPZ.SHF.transfer_partSequence_of` (Proposition 2.4(i) and the limit `γ(v_k) → γ_*` of (ii),
  `Transfer.partSequence.Stmt`), in `Transfer/Sequence.lean`, given Lemma 2.3(d)
  (`KernelLimit.partMoments.Stmt`).
* `KPZ.SHF.transfer_partBounds_of` (Proposition 2.4(ii)-(vi), `Transfer.partBounds.Stmt`), given
  Lemma 2.3(c), (d) (`KernelLimit.partFunctions.Stmt`, `KernelLimit.partMoments.Stmt`): (iv) is
  `Transfer.transfer_tails_of` (`Transfer/Tails.lean`); (ii), (iii), (v) are
  `Transfer.transfer_growth_of` (`Transfer/Growth.lean`); (vi) is `Transfer.transfer_box_of`
  (`Transfer/Box.lean`, `Transfer/BoxLimit.lean`), whose bound `|γ_*| ≤ C` comes from (ii).

Lemma 2.3(c) is used only for (vi): the joint law of the gains at finitely many ends, and the
continuity of the gain of the limit in the ends. Every other part uses only Lemma 2.3(d).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace KPZ.SHF

/-- **Proposition 2.4(ii)-(vi)** (`p.transfer`, `paper-shf/sections/02-setting.tex:185-197`), given
Lemma 2.3(c), (d) (`KernelLimit.partFunctions.Stmt`, `KernelLimit.partMoments.Stmt`). -/
public theorem transfer_partBounds_of (hc : KernelLimit.partFunctions.Stmt)
    (hd : KernelLimit.partMoments.Stmt) : Transfer.partBounds.Stmt := by
  refine ⟨Transfer.transfer_tails_of hd, fun η => ?_⟩
  obtain ⟨δ, T₀, C, c, hδ, hδ4, hT₀, hC, hc0, hgrowth⟩ := Transfer.transfer_growth_of hd η
  have hγ : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Flow Ω), IsRefLimitPoint η P Z → |flowFreeEnergy P Z 1| ≤ C := by
    intro Ω _ P _ Z hZ
    obtain ⟨⟨-, h1, h2, -⟩, -⟩ := hgrowth Ω P Z hZ
    exact abs_le.2 ⟨h1, by linarith⟩
  obtain ⟨Cpα, hCpα, hbox⟩ := Transfer.transfer_box_of hc hd η hC.le hγ
  refine ⟨δ, T₀, C, c, hδ, hδ4, hT₀, hC, hc0, Cpα, hCpα, fun Ω _ P _ Z hZ => ?_⟩
  obtain ⟨⟨hlim, h1, h2, h3⟩, hiii, hv⟩ := hgrowth Ω P Z hZ
  exact ⟨hlim, h1, h2, h3, hiii, hv, fun T α p hT hα hp => hbox Ω P Z hZ T α p hT hα hp⟩

end KPZ.SHF
