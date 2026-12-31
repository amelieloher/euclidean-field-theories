module

public import Phi44.Defs.S8b.BareDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proposition 8.13 (`p.zstep`, paper line 2196): the step differentiated in the bare mass
-/

@[expose] public section

open Filter
open scoped Topology

namespace Phi44

/-- **Proposition 8.13** (`p.zstep`, paper lines 2196–2208, proof 2142–2182; definitions 2117–2125).

Paper: *Let `A ≥ 1`, let `K'` be sufficiently large depending on `A`, and `g` sufficiently small depending on `A` and `K'`. Let
`(n, θ')` be a stop, `m < n` and `0 ≤ a ≤ A g_m`, and let `H_m` be in the window with allowance `a` at every `λ` of an open
interval. Then the coordinates of `H_m` and of `H_{m+1}` are continuously differentiable on this interval, and there, for
`j ∈ {m, m+1}`, `ℓ_j⁻² |∂_λ ν_j| ≤ C E_j` and `|z_j - z°_j| ≤ C g_j E_j`. If `z_m > 0` and `E_m ≤ K' g_m z_m` at some `λ` of the
interval, then there `z_{m+1}/z_m = 1 - β_m g_m/3 + O(g_m² + a)` and `E_{m+1} ≤ ½ E_m + C g_m z_m`, where `C` does not depend
on `K'`.*

Form of the Lean statement.
* `H_m(λ)` is the energy of the flow at the bare mass `λ` on the side of the step, `stepEnergy b Q M λ g m`, and
  `H_{m+1}(λ) = flowEnergy b Q M λ g (m+1) = rgStep H_m(λ)` (`flowEnergy_succ`). The paper's `H_m` is the energy of the flow:
  Step 1 differentiates the density of the spins in `λ` (line 2213).
* "Open interval": `Set.Ioo α β` with `-1 ≤ α < β ≤ 1`, inside the standing range `λ ∈ [-1, 1]` of the bare mass (line 1651;
  without it the statement would claim the estimates on intervals outside the paper's family). Every use lies
  inside: the band `|λ - t_0/(1 - t_0/64)| ≤ C̄g` of shooting has `|λ| ≤ 2θ + C̄g < 1` for small `θ` and `g`. The coordinates `(ν_m, r_m, g_m)` of `H_m` are the functions `ν r gm` of the
  hypothesis (the window at every `λ` is stated with them; by Lemma 8.4 they are the unique coordinates). The coordinates of
  `H_{m+1}` are asserted to exist as `C¹` functions `ν' r' g'` (their uniqueness is Theorem 8.10).
* Reading: `a ≥ 0` is fixed, and at every `λ` of the interval `H_m` is in the window with
  allowance `a` and `a ≤ A g_m(λ)`. "`C` does not depend on `K'`" is claimed for the constant `C₂` of the last bound only.
* `E_j ≤ ε` is `DerivRemainderLE` (no infimum): each bound with `E_j` on the right is stated for every `ε ≥ E_j`, which is
  equivalent since the set of such `ε` is closed. `E_m` and `z°_m` are at `(ν_m(λ), t_m)` with `Ḣ_m = bareDeriv b m H_m(·) λ`,
  `E_{m+1}`, `z°_{m+1}` at `(ν_{m+1}(λ), t_{m+1})`. `z_j = zCoord b j ν_j r_j λ`. "`O(g_m² + a)`" is `≤ C₁(g_m² + a)`.
* `β_m = betaCoef` at `(ν_m(λ), t_m)` (line 1795).
* Domain: at every `λ` of the interval the conclusion first states
  that `λ ↦ H_m(λ)(φ)` and `λ ↦ H_{m+1}(λ)(φ)` are differentiable at every field (so `Ḣ_j = bareDeriv` is the paper's, not the
  junk `0` of `deriv`) and that `E_m`, `E_{m+1}` are finite (some `ε` satisfies `DerivRemainderLE`, which contains `Ḣ_j ∈ C³`
  and the integrability of `Ḣ_j''` under the reference), so that the bounds stated "for every `ε ≥ E_j`" are not vacuous.
  `H_{m+1} = rgStep H_m` is the paper's by `FlowDomain.Stmt` (`Statements/Background/FlowDomain.lean`), which states
  `StepDomain` at every bare mass.
* Order of the constants (lines 1661, 2198): the constants of Section 7.2, `b`, `θ`, `Λ'`, `ς`, `Q`; then `K` (large: the window
  uses `K`; the paper fixes it before `A`); then `A ≥ 1`; then `C₂` (independent of `K'`); then `K'` large; then `C₁`; then `g`
  small. -/
def BareMassStep.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
  ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ᶠ K in atTop, ∀ A : ℝ, 1 ≤ A → ∃ C₂ > (0 : ℝ), ∀ᶠ K' in atTop, ∃ C₁ > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n → ∀ a : ℝ, 0 ≤ a → ∀ α β : ℝ, -1 ≤ α → α < β → β ≤ 1 →
  ∀ ν r gm : ℝ → ℝ,
    (∀ mass ∈ Set.Ioo α β, a ≤ A * gm mass ∧
      InWindow b m (b * levelSide Q b M (m + 1)) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ (s.sched m) K K' g a
        (stepEnergy b Q M mass g m) (ν mass) (r mass) (gm mass)) →
    ContDiffOn ℝ 1 ν (Set.Ioo α β) ∧ ContDiffOn ℝ 1 r (Set.Ioo α β) ∧ ContDiffOn ℝ 1 gm (Set.Ioo α β) ∧
    ∃ ν' r' g' : ℝ → ℝ,
      ContDiffOn ℝ 1 ν' (Set.Ioo α β) ∧ ContDiffOn ℝ 1 r' (Set.Ioo α β) ∧ ContDiffOn ℝ 1 g' (Set.Ioo α β) ∧
      (∀ mass ∈ Set.Ioo α β, IsCoords b (m + 1) (levelSide Q b M (m + 1)) θ (s.sched (m + 1))
        (flowEnergy b Q M mass g (m + 1)) (ν' mass) (r' mass) (g' mass)) ∧
      ∀ mass ∈ Set.Ioo α β,
        -- the domain: `Ḣ_m`, `Ḣ_{m+1}` are true derivatives, and `E_m`, `E_{m+1}` are finite
        (∀ φ, DifferentiableAt ℝ (fun l => stepEnergy b Q M l g m φ) mass) ∧
        (∀ φ, DifferentiableAt ℝ (fun l => flowEnergy b Q M l g (m + 1) φ) mass) ∧
        (∃ ε : ℝ, DerivRemainderLE b m (b * levelSide Q b M (m + 1)) ϱ' (ν mass) (s.sched m)
          (bareDeriv b m (fun l => stepEnergy b Q M l g m) mass) ε) ∧
        (∃ ε : ℝ, DerivRemainderLE b (m + 1) (levelSide Q b M (m + 1)) ϱ' (ν' mass) (s.sched (m + 1))
          (bareDeriv b (m + 1) (fun l => flowEnergy b Q M l g (m + 1)) mass) ε) ∧
        -- `j = m`
        (∀ ε : ℝ, DerivRemainderLE b m (b * levelSide Q b M (m + 1)) ϱ' (ν mass) (s.sched m)
            (bareDeriv b m (fun l => stepEnergy b Q M l g m) mass) ε →
          ((b : ℝ) ^ m)⁻¹ ^ 2 * |deriv ν mass| ≤ C₁ * ε ∧
          |zCoord b m ν r mass - zCirc b m (b * levelSide Q b M (m + 1)) (ν mass) (s.sched m)
              (bareDeriv b m (fun l => stepEnergy b Q M l g m) mass)| ≤ C₁ * gm mass * ε) ∧
        -- `j = m + 1`
        (∀ ε : ℝ, DerivRemainderLE b (m + 1) (levelSide Q b M (m + 1)) ϱ' (ν' mass) (s.sched (m + 1))
            (bareDeriv b (m + 1) (fun l => flowEnergy b Q M l g (m + 1)) mass) ε →
          ((b : ℝ) ^ (m + 1))⁻¹ ^ 2 * |deriv ν' mass| ≤ C₁ * ε ∧
          |zCoord b (m + 1) ν' r' mass - zCirc b (m + 1) (levelSide Q b M (m + 1)) (ν' mass) (s.sched (m + 1))
              (bareDeriv b (m + 1) (fun l => flowEnergy b Q M l g (m + 1)) mass)| ≤ C₁ * g' mass * ε) ∧
        -- the ratio and the recursion of the derivative remainder
        (0 < zCoord b m ν r mass →
          DerivRemainderLE b m (b * levelSide Q b M (m + 1)) ϱ' (ν mass) (s.sched m)
            (bareDeriv b m (fun l => stepEnergy b Q M l g m) mass) (K' * gm mass * zCoord b m ν r mass) →
          |zCoord b (m + 1) ν' r' mass / zCoord b m ν r mass -
              (1 - betaCoef b m (levelSide Q b M (m + 1)) (ν mass) (s.sched m) * gm mass / 3)| ≤
            C₁ * (gm mass ^ 2 + a) ∧
          ∀ ε : ℝ, DerivRemainderLE b m (b * levelSide Q b M (m + 1)) ϱ' (ν mass) (s.sched m)
              (bareDeriv b m (fun l => stepEnergy b Q M l g m) mass) ε →
            DerivRemainderLE b (m + 1) (levelSide Q b M (m + 1)) ϱ' (ν' mass) (s.sched (m + 1))
              (bareDeriv b (m + 1) (fun l => flowEnergy b Q M l g (m + 1)) mass)
              (ε / 2 + C₂ * gm mass * zCoord b m ν r mass))

end Phi44
