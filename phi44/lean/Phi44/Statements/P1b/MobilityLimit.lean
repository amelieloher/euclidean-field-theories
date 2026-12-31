module

public import Phi44.Defs.P1b.Critical
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Complex

/-!
# Intermediate statement: the infimum `η_∞` is the limit of the mobilities at length `R` (paper, line 270)
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44

/-- **Intermediate statement** (paper line 270, proved in the proof of Theorem E, lines 5016–5054, with Theorem 13.11
`t.mobility` and Lemma 13.7 `l.infvol`): "By the optimality of (e.BLthree), the mobility of Theorem D is the infimum of
`‖∂F‖²/‖∂ΠF‖²` over all `F` in the domain of `∂` with `∂ΠF ≠ 0`."

The proofs of Section 13 define `η_∞` by `η_∞^{-1} = lim_{R→∞} α_R(0)` (Theorem 13.11, line 4886), with
`α_R(0) = R²(𝒜_R(0) − 𝒜_∞(0)) = R²𝒜_R(0)` since `𝒜_∞(0) = 0` (Lemma 13.7). In Lean `η_∞ = criticalMobility g` is the
infimum, so this statement — `R²𝒜_R(0) → η_∞^{-1}` for every solution of the critical dynamics, equivalently `η(R) → η_∞` —
is what lets the proofs of Theorem D (lines 4933, 4959), Proposition 1.3 (via Theorem 14.1, line 5332) and every other user of
Theorem 13.11 read the paper's `η_∞` as `criticalMobility g`. It also states `η_∞ > 0`.

Its proof is Steps 1–2 of the proof of Theorem E: the representation of the multiplier `α_R − 1` of
`𝓔(ℬ + s)^{-1}𝓔*` (lines 5016–5041: `t.crit`, `l.generator`, `l.kernel`, `l.infvol`,
`Phi44.CriticalSlowForm.Stmt`), the global bound `α_R(p) ≤ lim α_R(0)` (lines 5043–5048: `t.short`, `l.momenta`, `l.spectral`,
`t.mobility`), and the two-sided bound on the quotient (lines 5050–5054).
It does not use Theorem D or Proposition 1.3 (no cycle).

The conclusion contains `CriticalObjectsWellDefined g` and, for each solution and `R > 0`, `SymbolWellDefined`
(so `𝒜_R(0)` is not the junk inverse of `0`). -/
def MobilityEqLimit.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    CriticalObjectsWellDefined g ∧ 0 < criticalMobility g ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      (∀ R : ℝ, 0 < R → SymbolWellDefined φ P R) ∧
      Tendsto (fun R : ℝ => (R : ℂ) ^ 2 * dynSymbol φ P R 0) atTop (𝓝 ((criticalMobility g)⁻¹ : ℂ))

end Phi44
