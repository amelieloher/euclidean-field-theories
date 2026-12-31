module

public import SigmaModel.Proofs.Tools.EdgeSide.Correction
public import SigmaModel.Proofs.Tools.EdgeSide.Inverse

/-! The comparison at fixed side for the last clause of `EdgeMap` (L6799-L6805) is proved in
`SigmaModel.Tools.EdgeSide`: `residual_diff`, `stream_diff`, `correction_diff` (for `Input.J` and for
its product with the inverse of the output lift) and `inverse_diff`. Do not prove it again: what is
left for that clause is the average over the symmetries. -/
