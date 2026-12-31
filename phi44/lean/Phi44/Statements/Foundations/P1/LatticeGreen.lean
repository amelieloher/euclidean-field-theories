module

public import Phi44.Defs.P1.LatticeOps
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Background: the Green function of `−Δ` on `ℤ⁴`

`Phi44.latticeGreen` is defined by its Fourier integral. This statement certifies that it is the Green function of line 79:
`1/ω` is integrable on `[-π,π]⁴` (so the integral is not a junk value), `−ΔG₀ = δ₀`, and `G₀(x) → 0` as `|x| → ∞`. A function
with these properties is unique (bounded harmonic functions on `ℤ⁴` are constant).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44

/-- `G₀` is the Green function of `−Δ` on `ℤ⁴` (line 79). -/
def LatticeGreenFunction.Stmt : Prop :=
  IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone ∧
    (∀ x : Site, -latticeLaplacian latticeGreen x = if x = 0 then 1 else 0) ∧
    Tendsto latticeGreen cofinite (𝓝 0)

end Phi44
