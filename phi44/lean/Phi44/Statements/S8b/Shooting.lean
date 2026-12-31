module

public import Phi44.Defs.S8b.BareDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Lemma 8.14 (`l.shoot`, paper line 2263): shooting
-/

@[expose] public section

open Filter
open scoped Topology

namespace Phi44

/-- **Lemma 8.14** (`l.shoot`, paper lines 2254–2271, proof 2205–2256; repaired wording of the second version).

Paper: *Let `u_m = (g⁻¹ + m)⁻¹`. Let `(n, θ')` be a stop with schedule `t_m`, let `0 ≤ i ≤ n`, `A ≥ 0` and `C̄ > 0`, and let
`a_m = A u_i b^{2(m-i)}` be the allowance at level `m`. For `0 ≤ j ≤ i` let `I_j` be the set of `λ` with
`|λ - t_0/(1 - t_0/64)| ≤ C̄g` such that for `0 ≤ m ≤ j` the energy `H_m` has coordinates with mass `t_m` and
`-a_m - K'u_m² ≤ r_m ≤ K'u_m²` (e.walls).
There are `c, C > 0`, and for every `A` a number `C̄`, nondecreasing in `A`, such that the following holds if `K'` is
sufficiently large depending on `A`, and `g` sufficiently small depending on `A` and `K'`. `I_i` is a closed interval on which
`r_i` is a continuously differentiable increasing map onto `[-a_i - K'u_i², K'u_i²]`. On `I_i`, `ν_0 = 1`,
`|z_0 - 1| + |g_0/g - 1| ≤ C(g + t_0 + a_0)`, and for `m ≤ i`: `c u_m ≤ g_m ≤ C u_m`, `c(1 + gm)^{-1/3} ≤ z_m ≤ C`,
`¼ℓ_m² z_m ≤ ∂_λ r_m ≤ 2ℓ_m² z_m`. With `K'' = 2K'/c²`, on an open interval containing `I_i` each `H_m`, `m ≤ i`, is in the
window with allowance `a_m` and with `K''` in place of `K'`, and on `I_i`, `E_m ≤ K'' g_m z_m`.*

Form of the Lean statement.
* `I_j = WallSet b Q M θ g n θ' i A C̄ K' j`; `H_m = flowEnergy b Q M λ g m`. Ruling D7: the coordinates are not defined by
  choice. The statement asserts that on the open interval `(α', β')` the coordinates of every `H_m`, `m ≤ i`, exist and are
  unique (`UniqueFlowCoords`), and then states every claim for **every** family `ν r gm : ℕ → ℝ → ℝ` of coordinates there
  (`IsFlowCoords`); by uniqueness all such families agree on `(α', β')`, and one exists. `z_m = zCoord b m ν_m r_m`, `E_m ≤ ε` is `DerivRemainderLE` at `(ν_m(λ), t_m)` with
  `Ḣ_m = bareDeriv b m (λ ↦ H_m(λ))`.
* **The band constant.** The paper's "for every `A` a number `C̄(A)`,
  nondecreasing in `A`" is stated as: there is a nondecreasing `T`, and the conclusion holds for **every** `C̄ ≥ T(A)` (with `K'`
  and `g` thresholds depending on `C̄`). With `C̄(A) = T(A)` this is the paper's statement; it is stronger only in allowing a
  wider band, which the proof gives (report, §D-S8b-1). `C̄` must be a universally quantified argument because the masses
  `λ⁺`, `λ_M`, `λ⁻` defined from `I_i` are shared by later statements (rule 3).
* "`I_i` is a closed interval": `I_i = [α, β]` with `α < β` (the image is an interval of positive length). "Continuously
  differentiable": on an open interval `(α', β') ⊇ [α, β]`, where also the window holds, for all coordinates of all levels
  `m ≤ i` (Proposition 8.13 gives this; the paper's `∂_λ r_m` on `I_i` is the derivative of this extension).
* `(1 + gm)^{-1/3}` is a real power.
* Domain: on `I_i` the conclusion states, with `E_m ≤ K''g_mz_m`, that `λ ↦ H_m(λ)(φ)` is differentiable at every
  field (so `bareDeriv` is the paper's `Ḣ_m`); `DerivRemainderLE` itself contains `Ḣ_m ∈ C³` and the integrability of `Ḣ_m''`.
  `H_m = rgStep H_{m-1}` and the laws are the paper's by `FlowDomain.Stmt` (`Statements/Background/FlowDomain.lean`, at every
  bare mass).
* Order of the constants: the constants of Section 7.2, `b`, `θ`, `Λ'`, `ς`, `Q`; then `K` (large: at least twice what
  Proposition 7.5 needs); then `c`, `C` (independent of `A`, `K'`, `C̄`); then `T`; then `A ≥ 0`, `C̄ ≥ T(A)`, `K'` large, `g`
  small. -/
def Shooting.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
  ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ᶠ K in atTop, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ T : ℝ → ℝ, Monotone T ∧
  ∀ A : ℝ, 0 ≤ A → ∀ Cbar : ℝ, T A ≤ Cbar → ∀ᶠ K' in atTop, ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M : ℕ) (s : Stop b θ M) (i : ℕ), i ≤ s.n →
    -- the closed interval `I_i` and an open interval around it, on which the coordinates exist and are unique
    ∃ α β α' β' : ℝ, α < β ∧ α' < α ∧ β < β' ∧
      WallSet b Q M θ g s.n s.θ' i A Cbar K' i = Set.Icc α β ∧
      UniqueFlowCoords b Q M θ g s.sched i (Set.Ioo α' β') ∧
      ∀ ν r gm : ℕ → ℝ → ℝ, IsFlowCoords b Q M θ g s.sched i (Set.Ioo α' β') ν r gm →
        -- regularity and the window on the open interval
        (∀ m ≤ i,
          ContDiffOn ℝ 1 (ν m) (Set.Ioo α' β') ∧ ContDiffOn ℝ 1 (r m) (Set.Ioo α' β') ∧
          ContDiffOn ℝ 1 (gm m) (Set.Ioo α' β') ∧
          ∀ mass ∈ Set.Ioo α' β',
            InWindow b m (levelSide Q b M m) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ (s.sched m) K (2 * K' / c ^ 2) g
              (A * couplingScale g i * (b : ℝ) ^ (2 * ((m : ℤ) - i))) (flowEnergy b Q M mass g m)
              (ν m mass) (r m mass) (gm m mass)) ∧
        -- the map `r_i`
        StrictMonoOn (r i) (Set.Icc α β) ∧
        r i '' Set.Icc α β =
          Set.Icc (-(A * couplingScale g i) - K' * couplingScale g i ^ 2) (K' * couplingScale g i ^ 2) ∧
        -- the bounds on `I_i`
        ∀ mass ∈ Set.Icc α β,
          ν 0 mass = 1 ∧
          |zCoord b 0 (ν 0) (r 0) mass - 1| + |gm 0 mass / g - 1| ≤
            C * (g + s.sched 0 + A * couplingScale g i * (b : ℝ) ^ (2 * ((0 : ℤ) - i))) ∧
          ∀ m ≤ i,
            c * couplingScale g m ≤ gm m mass ∧ gm m mass ≤ C * couplingScale g m ∧
            c * (1 + g * m) ^ (-(1 / 3 : ℝ)) ≤ zCoord b m (ν m) (r m) mass ∧ zCoord b m (ν m) (r m) mass ≤ C ∧
            1 / 4 * ((b : ℝ) ^ m) ^ 2 * zCoord b m (ν m) (r m) mass ≤ deriv (r m) mass ∧
            deriv (r m) mass ≤ 2 * ((b : ℝ) ^ m) ^ 2 * zCoord b m (ν m) (r m) mass ∧
            (∀ φ, DifferentiableAt ℝ (fun l => flowEnergy b Q M l g m φ) mass) ∧
            DerivRemainderLE b m (levelSide Q b M m) ϱ' (ν m mass) (s.sched m)
              (bareDeriv b m (fun l => flowEnergy b Q M l g m) mass)
              (2 * K' / c ^ 2 * gm m mass * zCoord b m (ν m) (r m) mass)

end Phi44
