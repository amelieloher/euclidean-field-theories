module

public import SigmaModel.Proofs.Bg.Oper.Wave.Graph
public import SigmaModel.Proofs.Bg.Oper.Wave.Regularization
public import SigmaModel.Proofs.Bg.Oper.Wave.Approximation

/-!
# `SpectrumWaveGroup.Stmt`

The first-order isometric group of the closed gradient and its adjoint at L7402–L7407.
-/

public section

namespace SigmaModel.Bg

/-- The block wave group is strongly continuous and differentiates on the block graph. -/
theorem SpectrumWaveGroup.proof : SpectrumWaveGroup.Stmt := by
  intro E _ _ _ F _ _ _ G hG
  let V := WithLp 2 (E × F)
  obtain ⟨K, hK, hblock, hself⟩ := SpectrumWaveGraph.proof E F G hG
  obtain ⟨B, hB, hcomm, hlim⟩ := SpectrumWaveRegularization.proof V K hK hself
  obtain ⟨W, hzero, hadd, hiso, hcont, hderiv⟩ :=
    SpectrumWaveApproximation.proof V K hK B hB hcomm hlim
  refine ⟨W, hzero, hadd, hiso, hcont, ?_⟩
  intro f z a d hf ha
  exact hderiv _ _ ((hblock f z a d).mpr ⟨hf, ha⟩)

end SigmaModel.Bg
