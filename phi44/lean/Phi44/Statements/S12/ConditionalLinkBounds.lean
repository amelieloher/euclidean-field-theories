module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Lemma 12.1 (`l.onelink`, paper line 3890): one link
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal Matrix

namespace Phi44

/-- **Lemma 12.1** (`l.onelink`, paper lines 3889–3901, proof 3831–3842).

Paper: *Let `0 ≤ j < M`. For every field `φ'` at level `j + 1`, sites `u, x` at level `j` and sites `y, y'` at level `j + 1`, with
an absolute constant `c > 0`,
`|𝒥_j(u, y)| ≤ C e^{-c|u-by|/b}`,
`‖E_j(u, y)‖_8 ≤ C g_j e^{-c|u-by|/b} ⟦1⟧_c(y; φ'/4)`,
`‖∂_{φ(x)} 𝒥_j(u, y)‖_8 ≤ C g_j e^{-c(|u-by|+|x-by|)/b} ⟦1⟧_c(y; φ'/4)`,
`‖∂_{φ'(y')} 𝒥_j(u, y)‖_8 ≤ C g_j e^{-c|u-by|/b - c|y-y'|} ⟦1⟧_c(y; φ'/4)`,*
where `‖·‖_8` is the norm of `L⁸` of the law of `φ_j` given `φ_{j+1} = φ'` (line 3880), `𝒥_j = 𝒥_V` for `V = H_j` (line 3858),
and `E_j = 𝒥_j - J_j` with the Gaussian link `J_j = Γ_j T^*` at `(ν_j, t_j)` (line 3875).

Setting: the tuned torus of depth `M` of `T : TunedFlow D g` (see `ResponseComparison.Stmt`); the level `j` is written on the side `b · L/ℓ_{j+1}` of one step, with the
energy `stepEnergy` of the chain; `Jl` is the link (`IsLink`: `IsTransfer` at every `φ'`; it exists and is unique,
`TransferMatrix.ExistsUnique.Stmt`). `J_j = refJ b j … ν_j t_j` with `ν_j = T.nu M j`, `g_j = T.coup M j` (the coordinates of the tuned flow),
`t_j = schedAt b M θ j`;
`⟦1⟧_c(y; φ'/4) = envGrowth c 1 ![y] (φ'/4)`. `‖·‖_8` is `eLpNorm · 8` of the conditional law.

Order of the constants: `c` is absolute and comes first; then the setup `D`; then `C`; then `g`.
Domains: the conditional law is the paper's (`FlowDomain.Stmt`, `StepDomain` of every step).

Form of the Lean statement: the first bound holds at every field `φ` (the paper's `L^∞`; the link is continuous); the derivatives
are classical (the link is smooth in `φ` and `φ'`, `TransferMatrix.SmoothInParameters.Stmt`). -/
def ConditionalLinkBounds.Stmt : Prop :=
  ∃ c > (0 : ℝ),
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
    let Ch := depthChain D.b D.Q M (T.lam M) g
    ∀ (j : ℕ) (hj : j < M)
      (Jl : TorusField (levelSide D.Q D.b M (j + 1)) → TorusField (D.b * levelSide D.Q D.b M (j + 1)) →
        Matrix (TorusSite (D.b * levelSide D.Q D.b M (j + 1))) (TorusSite (levelSide D.Q D.b M (j + 1))) ℝ),
    IsLink D.b (Ch.stepEnergy j hj) Jl →
    ∀ (φ' : TorusField (levelSide D.Q D.b M (j + 1))) (u x : TorusSite (D.b * levelSide D.Q D.b M (j + 1)))
      (y y' : TorusSite (levelSide D.Q D.b M (j + 1))),
      let gj := T.coup M j
      let νj := T.nu M j
      let law := conditionalLaw D.b (Ch.stepEnergy j hj) φ'
      let grow := envGrowth c (fun _ => 1) ![y] (fun z => φ' z / 4)
      let duy := torusDist u (scaleSite D.b y)
      (∀ φ, |Jl φ' φ u y| ≤ C * Real.exp (-c * duy / D.b)) ∧
      eLpNorm (fun φ => Jl φ' φ u y - refJ D.b j (levelSide D.Q D.b M (j + 1)) νj (schedAt D.b M D.θ j) u y) 8 law ≤
        ENNReal.ofReal (C * gj * Real.exp (-c * duy / D.b) * grow) ∧
      eLpNorm (fun φ => sitePartial x (fun ψ => Jl φ' ψ u y) φ) 8 law ≤
        ENNReal.ofReal (C * gj * Real.exp (-c * (duy + torusDist x (scaleSite D.b y)) / D.b) * grow) ∧
      eLpNorm (fun φ => sitePartial y' (fun ψ' => Jl ψ' φ u y) φ') 8 law ≤
        ENNReal.ofReal (C * gj * Real.exp (-c * duy / D.b - c * torusDist y y') * grow)

end Phi44
