module

public import SigmaModel.Statements.Ends.Construction
import SigmaModel.Proofs.Ends.SquareReplacement.Equivariance
import SigmaModel.Proofs.Ends.SquareReplacement.Mass
import SigmaModel.Proofs.Ends.SquareReplacement.Smooth
import SigmaModel.Proofs.Ends.SquareReplacement.Transport
import SigmaModel.Proofs.Hist.Data.Basic

/-! `CompactSquareReplacement`, the rotation replacement of one square without
observations (P2:L1708–1722, L1750–1753, L1769). -/

public section

open SigmaModel.Compact

namespace SigmaModel

theorem CompactSquareReplacement.proof : CompactSquareReplacement.Stmt := by
  intro Bw kf D hkD
  obtain ⟨C, hC, hsmooth⟩ := CompactSquareReplacement.exists_rule_smooth
  obtain ⟨μ, hμ, hmass⟩ := CompactSquareReplacement.exists_rule_mass Bw kf
  let B := max C (Bw 9)
  have hCB : C ≤ B := le_max_left _ _
  have hB : 1 ≤ B := hC.trans hCB
  refine ⟨B, μ, hB, hμ, fun _ _ y r w => CompactSquareReplacement.rule y r D w, ?_, ?_, ?_⟩
  · intro R _ _ y r hr w hw
    have h := CompactSquareReplacement.rule_geometry (r := r) w y D hr
    refine ⟨⟨⟨CompactSquareReplacement.rule_selector hw,
      CompactSquareReplacement.rule_local hw (hr.trans hkD),
      CompactSquareReplacement.rule_blocks w y r D,
      CompactSquareReplacement.rule_equivariant y r D hw,
      Hist.smoothMaps_mono (hsmooth R y r D w) (by linarith) hCB,
      CompactSquareReplacement.rule_weights hw hB (le_max_right _ _),
      h.1, h.2.1, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2, ?_⟩, hmass R y r D hr w hw⟩
    intro s O hO
    exact CompactSquareReplacement.rule_support s O hO
  · intro R R' _ _ hR _ A A' S m P hD y hy r hr w w' _ _ hw
    exact CompactSquareReplacement.rule_matches P hD (by omega) (hr.trans hkD) hy w w' hw
  · intro R _ _ σ hσ y r _ w w' _ _ hw
    exact CompactSquareReplacement.rule_carried hσ y r D w w' hw

end SigmaModel
