module

public import SigmaModel.Statements.Replace.Assembly

/-!
# CompactReplacement (P2:L1267–1273, L1400–1457)

The checked assembly combines filling, spread, single-site descent, annular
comparison and logarithmic inward iteration at common smallness thresholds.
-/

public section

namespace SigmaModel

theorem CompactReplacement.proof_of
    (hfill : CompactReplaceFill.Stmt)
    (hspread : CompactReplacementSpread.Stmt)
    (hsite : CompactReplaceSingleSite.Stmt)
    (hannular : CompactReplacementAnnular.Stmt)
    (hupper : CompactReplacementUpper.Stmt) : CompactReplacement.Stmt :=
  compactReplacementAssembly hfill hspread hsite hannular hupper

end SigmaModel
