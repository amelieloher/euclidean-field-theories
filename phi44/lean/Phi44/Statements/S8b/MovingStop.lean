module

public import Phi44.Defs.S8b.BareDerivative
public import Phi44.Defs.P1.LatticeOps
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Propositions 8.16–8.18 (`p.tangent`, `p.fixed`, `p.below`, paper lines 2358–2472)
-/

@[expose] public section

open Filter
open scoped Topology

namespace Phi44

/-- **Proposition 8.16** (`p.tangent`, paper lines 2358–2368, proof 2300–2327).

Paper: *In the setting of Theorem 8.15, the map `θ' ↦ λ⁺_{n,M}(θ')` is continuously differentiable, and at
`λ = λ⁺_{n,M}(θ')`: `∂λ⁺_{n,M}/∂θ' = (1 + O(g_n))/(ℓ_n² z_n)` and `|z_n g_i^{1/3}/(z_i g_n^{1/3}) - 1| ≤ Cg_i` (`0 ≤ i ≤ n`).
For every `θ'`, `|λ⁺_{n,M}(θ') - λ_M| ≤ Cℓ_n⁻²(1 + gn)^{1/3}` and `λ⁺_{n,M}(θ') = -3gG_0(0) + O(g² + ℓ_n⁻²)`, and if `n < M`,
then `|λ⁺_{n,M}(b⁻²θ) - λ⁺_{n+1,M}(θ)| ≤ Cℓ_n⁻²(g⁻¹ + n)⁻²(1 + gn)^{1/3}`.*

Form of the Lean statement.
* Ruling D7 (no definitions by choice): the map `θ' ↦ λ⁺_{n,M}(θ')` is any function `Λ` with `IsStopMass … n θ' … (Λ θ')`
  for all `θ' ∈ [b⁻²θ, θ]` (the last masses of the stops `(n, θ')`, line 398), and `λ_M` any `λ` with `IsTunedMass` (same `C̄`,
  `K'`). Theorem 8.15 (`TunedMass.Stmt`) asserts that each of these exists and is unique, so the statement is not vacuous.
  The coordinates at `Λ θ'` are any family `ν r gm` of coordinates on a neighbourhood of `Λ θ'` (`IsFlowCoords`; such a
  family exists and is unique there by Theorem 8.15); `z_n` needs a neighbourhood, being a derivative in `λ`.
* "Continuously differentiable" on the closed interval `[b⁻²θ, θ]`: `ContDiffOn ℝ 1` there, and the derivative is
  `derivWithin` on this interval (at the end points the one-sided derivative; constants report: "the endpoint derivative is the
  restriction of the local extension"). "`(1 + O(g_n))`": `|∂λ⁺/∂θ' · ℓ_n² z_n - 1| ≤ Cg_n`. "`O(g² + ℓ_n⁻²)`":
  `≤ C(g² + ℓ_n⁻²)`.
* `z_i`, `g_i` at `λ⁺_{n,M}(θ')` with the mass `t_i` of the stop `(n, θ')`; `G_0(0) = latticeGreen 0`.
* Order (constants report: "errors use B, K' and the last-mass lower bound; uniform in `θ'`, `g`"): `b`, `θ`, `Q`; `C̄`, `K'`;
  then `C`; then `g`. The constants of Section 7.2 and `K` do not appear in the statement and are chosen in the proof. -/
def MovingStop.Stmt : Prop :=
  ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ᶠ Cbar in atTop, ∀ᶠ K' in atTop, ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M n : ℕ), 1 ≤ n → n ≤ M →
  ∀ Lam : ℝ → ℝ, (∀ θ' ∈ Set.Icc (θ / (b : ℝ) ^ 2) θ, IsStopMass b Q M θ g n θ' Cbar K' (Lam θ')) →
  ∀ lamM : ℝ, IsTunedMass b Q M θ g Cbar K' lamM →
    ContDiffOn ℝ 1 Lam (Set.Icc (θ / (b : ℝ) ^ 2) θ) ∧
    (∀ θ' ∈ Set.Icc (θ / (b : ℝ) ^ 2) θ,
      (∀ S ∈ 𝓝 (Lam θ'), ∀ ν r gm : ℕ → ℝ → ℝ, IsFlowCoords b Q M θ g (schedAt b n θ') n S ν r gm →
        |derivWithin Lam (Set.Icc (θ / (b : ℝ) ^ 2) θ) θ' * (((b : ℝ) ^ n) ^ 2 * zCoord b n (ν n) (r n) (Lam θ')) - 1| ≤
          C * gm n (Lam θ') ∧
        ∀ i ≤ n,
          |zCoord b n (ν n) (r n) (Lam θ') * gm i (Lam θ') ^ (1 / 3 : ℝ) /
              (zCoord b i (ν i) (r i) (Lam θ') * gm n (Lam θ') ^ (1 / 3 : ℝ)) - 1| ≤ C * gm i (Lam θ')) ∧
      |Lam θ' - lamM| ≤ C * (((b : ℝ) ^ n) ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ) ∧
      |Lam θ' - -(3 * g * latticeGreen 0)| ≤ C * (g ^ 2 + (((b : ℝ) ^ n) ^ 2)⁻¹)) ∧
    (n < M → ∀ l₁ l₂ : ℝ, IsStopMass b Q M θ g n (θ / (b : ℝ) ^ 2) Cbar K' l₁ →
      IsStopMass b Q M θ g (n + 1) θ Cbar K' l₂ →
      |l₁ - l₂| ≤ C * (((b : ℝ) ^ n) ^ 2)⁻¹ * ((g⁻¹ + n) ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ))

/-- **Proposition 8.17** (`p.fixed`, paper lines 2399–2406, proof 2338–2376).

Paper: *Let `K'` be sufficiently large, `g` sufficiently small depending on `K'`, and `i ≥ 0`. There is a function `ϖ_i ≥ 0` on
`[0, ∞)` with `ϖ_i(h) → 0` as `h → 0`, independent of `M`, such that the following holds. Let `(n, θ')` and `(ň, θ̌')` be stops of
the torus of depth `M` with `n, ň ≥ i`. For the first let `t` be the scheduled mass at level `i`, and `ν_i, g_i, z_i` the values
at `λ = λ⁺_{n,M}(θ')`. For the second let `ť`, `ν̌_i, ǧ_i, ž_i` and `λ̌ = λ⁺_{ň,M}(θ̌')` be the same quantities. Then
`|ν_i - ν̌_i| + |g_i - ǧ_i| + |z_i - ž_i| ≤ ϖ_i(|λ - λ̌| + |t - ť|)`.*

Form of the Lean statement. `ϖ_i` is a function `ℝ → ℝ`, nonnegative on `[0, ∞)`, with `ϖ_i(h) → 0` as `h → 0` within
`[0, ∞)` (`𝓝[≥] 0`, the paper's domain). This includes `ϖ_i(0) = 0`, which is true: at `h = 0` the left
side vanishes, the coordinates of `H_i` with the same mass being unique near the common mass (Theorem 8.15). Ruling D7: `λ`, `λ̌`
are any masses with `IsStopMass` for the two stops (they exist and are unique by Theorem 8.15), and the coordinates are any
families of coordinates on neighbourhoods of `λ` and `λ̌` (with the masses `t = t_i`, `ť = ť_i` of the two stops), which exist
and are unique by Theorem 8.15; `z_i = zCoord` of their functions of `λ`. Order (constants
report: "the modulus may use `g`, `i`, B, `K'`; uniform in both stops and `M`"): `b`, `θ`, `Q`, `C̄`, `K'`, `g`, `i`, then `ϖ_i`,
then `M` and the stops. -/
def FixedLevelFlow.Stmt : Prop :=
  ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ᶠ Cbar in atTop, ∀ᶠ K' in atTop, ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ i : ℕ,
  ∃ ϖ : ℝ → ℝ, (∀ h, 0 ≤ h → 0 ≤ ϖ h) ∧ Tendsto ϖ (𝓝[≥] 0) (𝓝 0) ∧
  ∀ (M : ℕ) (s s' : Stop b θ M), i ≤ s.n → i ≤ s'.n →
  ∀ l l' : ℝ, IsStopMass b Q M θ g s.n s.θ' Cbar K' l → IsStopMass b Q M θ g s'.n s'.θ' Cbar K' l' →
  ∀ S ∈ 𝓝 l, ∀ S' ∈ 𝓝 l', ∀ ν r gm ν' r' gm' : ℕ → ℝ → ℝ,
    IsFlowCoords b Q M θ g s.sched i S ν r gm → IsFlowCoords b Q M θ g s'.sched i S' ν' r' gm' →
    |ν i l - ν' i l'| + |gm i l - gm' i l'| + |zCoord b i (ν i) (r i) l - zCoord b i (ν' i) (r' i) l'| ≤
      ϖ (|l - l'| + |s.sched i - s'.sched i|)

/-- **Proposition 8.18** (`p.below`, paper lines 2450–2460, proof 2392–2398).

Paper: *Let `A ≥ 1`, let `K'` be sufficiently large depending on `A`, and let `g` be sufficiently small depending on `A` and
`K'`. Let `1 ≤ n ≤ M`, and let `t_m = θb^{2(m-M)}`. There is `λ⁻_{n,M}` with
`0 < λ_M - λ⁻_{n,M} ≤ CAℓ_n⁻²(g⁻¹ + n)⁻¹(1 + gn)^{1/3}` at which each `H_m`, `0 ≤ m ≤ n`, is in the window with allowance
`Ab^{2(m-n)}(g⁻¹ + n)⁻¹` and with `CK'` in place of `K'`, and `r_n = -A/(g⁻¹ + n)` and `c/(g⁻¹ + n) ≤ g_n ≤ C/(g⁻¹ + n)`. The
constants `c`, `C` and `K` do not depend on `A`.*

Form of the Lean statement.
* `λ⁻_{n,M}` is a `λ` with `IsBelowMass b Q M θ g n A C̄ K' λ`, the point of `I_n` (Lemma 8.14 for the stop `(M, θ)`, `i = n`) at which
  `r_n = -Au_n`, as in the proof (line 2463). The statement asserts that this point is unique (`∃!`), which is more than "there
  is": `r_n` is strictly increasing on `I_n` (Lemma 8.14). Later statements (Proposition 9.3, Theorem 9.4) use this mass,
  so it is one object (rule 3).
* Ruling D7: the claims are stated for every `λ⁻` with `IsBelowMass` (exactly one exists, as asserted) and every `λ_M` with
  `IsTunedMass` (same `C̄`, `K'`; exactly one exists by Theorem 8.15). The coordinates with the mass `t_m = schedAt b M θ m`
  at `λ⁻` exist and are unique at every level `m ≤ n` (`UniqueFlowCoords` on `{λ⁻}`, asserted), and the claims hold for every
  family of them.
* Order: the constants of Section 7.2, `b`, `θ`, `Λ'`, `ς`, `Q`; `K` (independent of `A`); `c`, `C` (independent of `A`); then
  `A ≥ 1`, `C̄`, `K'`, `g`. -/
def BelowTunedMass.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
  ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ᶠ K in atTop, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ A : ℝ, 1 ≤ A →
  ∀ᶠ Cbar in atTop, ∀ᶠ K' in atTop, ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M n : ℕ), 1 ≤ n → n ≤ M →
    (∃! mass, IsBelowMass b Q M θ g n A Cbar K' mass) ∧
    ∀ mass, IsBelowMass b Q M θ g n A Cbar K' mass → ∀ lamM, IsTunedMass b Q M θ g Cbar K' lamM →
      0 < lamM - mass ∧
      lamM - mass ≤ C * A * (((b : ℝ) ^ n) ^ 2)⁻¹ * (g⁻¹ + n)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ) ∧
      UniqueFlowCoords b Q M θ g (schedAt b M θ) n {mass} ∧
      ∀ ν r gm : ℕ → ℝ → ℝ, IsFlowCoords b Q M θ g (schedAt b M θ) n {mass} ν r gm →
        (∀ m ≤ n,
          InWindow b m (levelSide Q b M m) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ (schedAt b M θ m) K (C * K') g
            (A * (b : ℝ) ^ (2 * ((m : ℤ) - n)) * (g⁻¹ + n)⁻¹) (flowEnergy b Q M mass g m)
            (ν m mass) (r m mass) (gm m mass)) ∧
        r n mass = -(A / (g⁻¹ + n)) ∧
        c / (g⁻¹ + n) ≤ gm n mass ∧ gm n mass ≤ C / (g⁻¹ + n)

end Phi44
