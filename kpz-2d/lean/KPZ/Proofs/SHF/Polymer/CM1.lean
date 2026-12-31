module

public import KPZ.Proofs.SHF.Polymer.CM1.Bridge
public import KPZ.Proofs.SHF.Polymer.CM1.Prelimit
public import KPZ.Proofs.SHF.Polymer.CM1.Limit
public import KPZ.Proofs.SHF.Polymer.CM1.LimitExists

/-!
# (CM1) at the limit points of the SHF paper (facade)

Source: `paper-shf/sections/07-polymer.tex:13` ((CM1)), `07-polymer.tex:30-33` ((e.N.junction)),
in the limit-point reading. For a reference limit point `Z₀`, the flow with gaps
`N^{*,ς}(ψ) = gapIntegral Z₀ b ς t ψ` is Cauchy in `L²` as `ς → 0⁺` and converges in `L²` and in
probability:
* `CM1/Bridge.lean`: the Fubini bridge between `gapIntegral` and Corollary 3.5's `𝒵^ς`;
* `CM1/Prelimit.lean`: the junction estimate for two gaps for the mollified flow;
* `CM1/Limit.lean`: `KPZ.SHF.gapCauchy_partBound`, `gapCauchy_partCauchy`,
  `gapCauchy_partMeasurable` (Fatou under convergence in law);
* `CM1/LimitExists.lean`: `KPZ.SHF.gapCauchy_partLimit` (completeness of `L²`).
-/
