module

public import Phi44.Defs.S8b.BareDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Theorem 8.15 (`t.tune`, paper line 2328): the tuned mass
-/

@[expose] public section

open Filter
open scoped Topology

namespace Phi44

/-- **Theorem 8.15** (`t.tune`, paper lines 2328–2340, proof 2272–2276; second version: "let `C̄` be the constant of Lemma 8.14
for `A = 0`").

Paper: *Let `K'` be sufficiently large and `g` sufficiently small depending on `K'`. Let `(n, θ')` be a stop with schedule
`t_m`. There is exactly one `λ = λ⁺_{n,M}(θ')` with `|λ - θ'ℓ_n⁻²/(1 - θ'ℓ_n⁻²/64)| ≤ C̄g` such that for `0 ≤ m ≤ n` the
energy `H_m` has coordinates with mass `t_m` and `|r_m| ≤ K'(g⁻¹ + m)⁻²`, and `r_n = 0`. At this `λ` and for `0 ≤ m ≤ n`,
`H_m` is in the window with allowance zero and with `CK'` in place of `K'`, and the hypotheses of Proposition 8.13 hold if
`m < n`. In (i) of Definition 7.3 one can take `(ν_m, t_m)`, with `|H_m''(0) - C_m⁻¹(ν_m, t_m)| ≤ Cg_m⟦1⟧_{ϱ'}`. Further
`ν_0 = 1`, `|g_0 - g| ≤ Cg(g + θ'ℓ_n⁻²)`, `|z_0 - 1| ≤ C(g + θ'ℓ_n⁻²)`, `c/(g⁻¹ + m) ≤ g_m ≤ C/(g⁻¹ + m)`,
`|g_{m+1}/g_m - 1| ≤ Cg_m` (`m < n`), `∑_{j=m}^n g_j² ≤ Cg_m`.*

Form of the Lean statement.
* "Exactly one `λ`": `∃! λ, IsStopMass b Q M θ g n θ' C̄ K' λ`. Ruling D7: the mass is not defined by choice; every other
  claim is stated for every `λ` with `IsStopMass` (there is exactly one). `t_0 = θ'ℓ_n⁻² = s.sched 0`.
* The coordinates: on an open interval `(α, β)` around `λ` the coordinates of every `H_m`, `m ≤ n`, exist and are unique
  (`UniqueFlowCoords`), and the claims hold for every family `ν r gm` of coordinates there (`IsFlowCoords`).
* **Band constant** (D-S8b-1, reading R9): the statement holds for every `C̄` above a threshold (`∀ᶠ C̄ in atTop`); the paper's
  `C̄ = C̄(0)` of Lemma 8.14 is such a value. `C̄` and `K'` are arguments of `IsStopMass`, so later statements name the same mass.
* "The hypotheses of Proposition 8.13 hold if `m < n`" (the proof: "with `K''` in place of `K'` … are Lemma 8.14"): on an open
  interval `(α, β)` around `λ`, every `H_m`, `m ≤ n`, has unique coordinates, which are `C¹` there, and is in the window with
  allowance `0` and `CK'` in place of `K'`; and at `λ`, `z_m > 0` and `E_m ≤ CK' g_m z_m`. These are the hypotheses of
  `BareMassStep.Stmt` with `a = 0`, `K''= CK'` (the window there is
  stated on the side `b * levelSide (m+1)`, which is `levelSide m` by `levelSide_succ`; with the family `ν r gm` of this
  statement).
* "In (i) of Definition 7.3 one can take `(ν_m, t_m)`": `AdmBase` with the size `K√g_m`.
* Domain: with `E_m ≤ CK'g_mz_m` the conclusion states that `λ ↦ H_m(λ)(φ)` is differentiable at the mass for
  every field (so `bareDeriv` is the paper's `Ḣ_m`); `DerivRemainderLE` contains `Ḣ_m ∈ C³` and the integrability of `Ḣ_m''`.
  The flow `H_m = rgStep H_{m-1}` is the paper's by `FlowDomain.Stmt` (`Statements/Background/FlowDomain.lean`).
* Added export (the margin `e.margin`, lines 2348–2353, proved right after the theorem from Theorem 8.10 with `a = 0` and
  used by Propositions 8.16–8.18): `|r_m| ≤ Cg_m²` with `C` independent of `K'`.
* Order of the constants (lines 1661, 2329): the constants of Section 7.2, `b`, `θ`, `Λ'`, `ς`, `Q`; `K` large; then `c`, `C`
  (independent of `K'` and of the band: the paper's `C` of the window and of the bounds comes from Lemma 8.14, whose `c`, `C`
  precede `A` and `C̄`); then `C̄`, `K'` large; then `g` small; then the depth, the stop and the levels. -/
def TunedMass.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
  ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ᶠ K in atTop, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ Cbar in atTop, ∀ᶠ K' in atTop, ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M : ℕ) (s : Stop b θ M),
    (∃! mass, IsStopMass b Q M θ g s.n s.θ' Cbar K' mass) ∧
    ∀ mass, IsStopMass b Q M θ g s.n s.θ' Cbar K' mass →
    -- an open interval around the mass with unique coordinates
    ∃ α β : ℝ, α < mass ∧ mass < β ∧ UniqueFlowCoords b Q M θ g s.sched s.n (Set.Ioo α β) ∧
    ∀ ν r gm : ℕ → ℝ → ℝ, IsFlowCoords b Q M θ g s.sched s.n (Set.Ioo α β) ν r gm →
      -- the window on the open interval (hypotheses of Proposition 8.13)
      (∀ m ≤ s.n,
        ContDiffOn ℝ 1 (ν m) (Set.Ioo α β) ∧ ContDiffOn ℝ 1 (r m) (Set.Ioo α β) ∧
        ContDiffOn ℝ 1 (gm m) (Set.Ioo α β) ∧
        ∀ l ∈ Set.Ioo α β,
          InWindow b m (levelSide Q b M m) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ (s.sched m) K (C * K') g 0
            (flowEnergy b Q M l g m) (ν m l) (r m l) (gm m l)) ∧
      -- the bounds at the mass
      ν 0 mass = 1 ∧
      |gm 0 mass - g| ≤ C * g * (g + s.θ' / ((b : ℝ) ^ s.n) ^ 2) ∧
      |zCoord b 0 (ν 0) (r 0) mass - 1| ≤ C * (g + s.θ' / ((b : ℝ) ^ s.n) ^ 2) ∧
      ∀ m ≤ s.n,
        AdmBase ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (levelSide Q b M m) (K * Real.sqrt (gm m mass))
          (flowEnergy b Q M mass g m) (ν m mass) (s.sched m) ∧
        (∀ x y, |hessian (flowEnergy b Q M mass g m) 0 x y -
            (refCov b m (levelSide Q b M m) (ν m mass) (s.sched m))⁻¹ x y| ≤ C * gm m mass * env ϱ' 1 ![x, y]) ∧
        |r m mass| ≤ C * gm m mass ^ 2 ∧
        c / (g⁻¹ + m) ≤ gm m mass ∧ gm m mass ≤ C / (g⁻¹ + m) ∧
        ∑ j ∈ Finset.Icc m s.n, gm j mass ^ 2 ≤ C * gm m mass ∧
        (m < s.n →
          |gm (m + 1) mass / gm m mass - 1| ≤ C * gm m mass ∧
          0 < zCoord b m (ν m) (r m) mass ∧
          (∀ φ, DifferentiableAt ℝ (fun l => flowEnergy b Q M l g m φ) mass) ∧
          DerivRemainderLE b m (levelSide Q b M m) ϱ' (ν m mass) (s.sched m)
            (bareDeriv b m (fun l => flowEnergy b Q M l g m) mass) (C * K' * gm m mass * zCoord b m (ν m) (r m) mass))

end Phi44
