module

public import KPZ.Defs.Growth

/-!
# Paper 2 (strong coupling): the unit `R_*` and the size `A(T)`

Sources: `paper-strong/sections/01-introduction.tex:26` ((e.Rstar)), `:77–80` ((e.units)),
`:84–109` (Definition 1.1 `d.size`); `paper-strong/sections/02-setting.tex:5`.

Paper 2 takes `R_* = ε e^{2π/v}` as the unit of length and `R_*²` as the unit of time, so that the
cutoff is `ε = e^{-2π/v}` (e.units). The size `A(T)` of Definition 1.1 is the size `A^∞` of the
two-ended height of the original paper (`twoEndedGrowthSize`, on the plane), at the cutoff `e^{-2π/v}`:
paper 2's kernel `K_{s,t}` (`01-introduction.tex:85–87`) has the noise on `[s+1, t-1]`, which is
`twoEndedMass` (`Defs/Products.lean`), and its gain `G_{s,t}(x,y) = H_{s,t}(x,y) - log p_{t-s}(y-x)`
is `twoEndedHeight`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace KPZ.Strong

/-- The cutoff in units of `R_*`: `ε = e^{-2π/v}`.

Paper 2, (e.units) (`01-introduction.tex:78–80`): "From now on we take `R_*` as the unit of length
and `R_*²` as the unit of time. Then `ε = e^{-2π/v} < 1`." Used for `v > 0`. -/
def starCutoff (v : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi / v))

/-- The length `R_* = ε e^{2π/v}` at which the perturbative coupling becomes infinite.

Paper 2, (e.Rstar) (`01-introduction.tex:26–28`). In units of `R_*` the cutoff is
`ε / R_* = starCutoff v` (`starCutoff_eq_div` in `Proofs/Strong/Units.lean`). -/
def starRadius (v ε : ℝ) : ℝ :=
  ε * Real.exp (2 * Real.pi / v)

/-- The size `A(T)` of the fluctuations, in units of `R_*`, on the plane.

Paper 2, Definition 1.1 (`d.size`, `01-introduction.tex:101–106`): "Let `G_T = G_{0,T}(0,0)` for
`T ≥ 2`. The size of the fluctuations over the time `T` is `A(T) = 1 + Var[G_T]^{1/2}` `(T ≥ 2)`,
and `A(T) = 1` for `1 ≤ T < 2`."

Lean form: `G_T` is `twoEndedHeight η (starCutoff v) v ξ 0 T 0 0`, and for `T ≥ 2` the value is
`twoEndedGrowthSize η (starCutoff v) v P ξ T`; the value `1` is also used for `T < 1`, which the
paper does not use. It is computed for the given white noise `ξ` under `P`; it does not depend on
them (`KPZ.Strong.size_congr`, `Proofs/Strong/Size.lean`), and for a white noise it equals
`twoEndedGrowthSize` for every `T`, including `T < 2` (`size_eq_twoEndedGrowthSize`, also in
`Proofs/Strong/Size.lean`). -/
def size (η : Mollifier) (v : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) : ℝ :=
  if T < 2 then 1 else twoEndedGrowthSize η (starCutoff v) v P ξ T

end KPZ.Strong
