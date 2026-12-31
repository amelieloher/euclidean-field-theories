module

public import Phi44.Defs.S9.CriticalFlow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Proposition 9.5 (`p.flow`, paper line 2908): the critical flow
-/

@[expose] public section

open Filter
open scoped Topology

namespace Phi44

/-- `β_* = 9 log b/(8π²)` (Proposition 8.12, paper line 2116). -/
noncomputable def betaStar (b : ℕ) : ℝ := 9 * Real.log b / (8 * Real.pi ^ 2)

/-- **Proposition 9.5** (`p.flow`, paper `phi44.tex` lines 2908–2925, proof 2855–2902, *The critical flow*).

Paper: "For every `m ≥ 0` the coordinates `g_m` and `ν_m` of the tuned tori converge as `M → ∞`. Their limits, denoted by the
same letters, satisfy, with `β_*` of Proposition 8.12, (e.limitflow)
`g_{m+1} = g_m − β_*g_m² + O(g_m³ + ℓ_m^{-c}g_m²)`, `ν_{m+1} = ν_m(1 + β_*g_m²/(48π²)) + O(g_m³ + ℓ_m^{-c}g_m²)`,
and consequently `1/g_m = 1/g + β_*m + O(1 + log(1 + gm))` and `∑_{i≥m} g_i² = g_m/β_* + O(g_m²)`. The stiffnesses `ν_m`
converge to a limit `ν_∞` as `m → ∞`, and `(ν_∞ − ν_m)/ν_∞ = g_m/(48π²) + O(g_m²)` and `ν_∞ = 1 + g/(48π²) + O(g²)`."

Objects. The setup `D : TunedSetup` and the structure `TunedFlow D g` (`Phi44.Defs.S9.TunedFlow`):
`T.lam M` a tuned mass, `T.nu M m`, `T.coup M m` the coordinates `ν_m`, `g_m` of `H_m` on the tuned torus of depth `M` with mass
`t_m = θb^{2(m-M)}` (line 2934), and `T.critNu m`, `T.critG m` their limits as `M → ∞` (with `T.tendsto_nu`, `T.tendsto_coup`).
`β_* = betaStar b`; `ℓ_m^{-c} = (b^m)^{-c}`.

Differences of form, with reasons.
* "the coordinates of the tuned tori converge" is the first clause: for every family of tuned masses `lam M`
  (`IsTunedMass`) and of coordinates `nu M m`, `coup M m` (`IsFlowCoords`, the fields of `TunedFlow` without the limits), the
  limits as `M → ∞` exist. No object is chosen; with Theorem 8.15 (`Phi44.TunedMass.Stmt`, existence of the tuned masses and
  coordinates) it gives `TunedFlowExists.Stmt`. The other claims hold for every `T : TunedFlow D g`, whose limits are those
  of the first clause ("denoted by the same letters").
* `ν_∞` (rule 3): the paper's `ν_∞` of Theorem A is one object, `stiffness g` of Part I. Here "`ν_m` converge to a limit
  `ν_∞`" is `∃ ν_∞` with `T.critNu → ν_∞` and the two bounds; the witness is unique (a limit), and Section 10 states that
  `T.critNu → stiffness g`.
* Every `O(·)` is a bound with one constant `C`; `c` is the exponent of `ℓ_m^{-c}`. Both are chosen after the setup and before
  `g` (line 1661). The same `c` serves as the constant of the lower bound
  below (taking a minimum), and the same `C` for all bounds (taking a maximum).
* Added conclusions, proved in the proof and used later (Sections 10–14 and `p.chi`, line 3035): `ν_0 = 1` and
  `|g_0 − g| ≤ Cg²` (Step 1), `c/(g⁻¹ + m) ≤ g_m ≤ C/(g⁻¹ + m)` and `|ν_m − 1| ≤ 1/4` (Step 4, line 2957).
* `∑_{i≥m} g_i²` is `∑' i, g_{m+i}²`, with the summability of `g_i²` stated (no junk value).
* `IsTunedMass` and `IsFlowCoords` read `flowEnergy`; for `g > 0` it is the paper's by `Phi44.FlowDomain.Stmt`.
  Division by `g_m` and `ν_∞` is safe: `g_m ≥ c/(g⁻¹ + m) > 0`, and `ν_∞ ≥ 3/4` follows from `|ν_m − 1| ≤ 1/4`.
* Order: `TunedSetup.Eventually` (`κ`, unused here; `b`, `θ`, `Q`, then `∀ᶠ C̄`, `∀ᶠ K'`), then `c`, `C`, then `g`. -/
def CriticalFlow.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    -- the coordinates of the tuned tori converge
    (∀ (lam : ℕ → ℝ) (nu coup : ℕ → ℕ → ℝ),
      (∀ M : ℕ, 1 ≤ M → IsTunedMass D.b D.Q M D.θ g D.Cbar D.K' (lam M)) →
      (∀ M : ℕ, 1 ≤ M → ∃ r : ℕ → ℝ → ℝ, IsFlowCoords D.b D.Q M D.θ g (schedAt D.b M D.θ) M {lam M}
        (fun j _ => nu M j) r (fun j _ => coup M j)) →
      ∀ m : ℕ, (∃ a : ℝ, Tendsto (fun M => nu M m) atTop (𝓝 a)) ∧ ∃ a : ℝ, Tendsto (fun M => coup M m) atTop (𝓝 a)) ∧
    ∀ T : TunedFlow D g,
      -- level zero, and the size of the coordinates
      T.critNu 0 = 1 ∧ |T.critG 0 - g| ≤ C * g ^ 2 ∧
      (∀ m : ℕ, c / (g⁻¹ + m) ≤ T.critG m ∧ T.critG m ≤ C / (g⁻¹ + m) ∧ |T.critNu m - 1| ≤ 1 / 4) ∧
      -- (e.limitflow)
      (∀ m : ℕ,
        |T.critG (m + 1) - (T.critG m - betaStar D.b * T.critG m ^ 2)| ≤
          C * (T.critG m ^ 3 + ((D.b : ℝ) ^ m) ^ (-c) * T.critG m ^ 2) ∧
        |T.critNu (m + 1) - T.critNu m * (1 + betaStar D.b * T.critG m ^ 2 / (48 * Real.pi ^ 2))| ≤
          C * (T.critG m ^ 3 + ((D.b : ℝ) ^ m) ^ (-c) * T.critG m ^ 2)) ∧
      -- consequences
      (∀ m : ℕ, |1 / T.critG m - (1 / g + betaStar D.b * m)| ≤ C * (1 + Real.log (1 + g * m))) ∧
      Summable (fun i => T.critG i ^ 2) ∧
      (∀ m : ℕ, |∑' i, T.critG (m + i) ^ 2 - T.critG m / betaStar D.b| ≤ C * T.critG m ^ 2) ∧
      -- the stiffness `ν_∞`
      ∃ nuInf : ℝ, Tendsto T.critNu atTop (𝓝 nuInf) ∧
        (∀ m : ℕ, |(nuInf - T.critNu m) / nuInf - T.critG m / (48 * Real.pi ^ 2)| ≤ C * T.critG m ^ 2) ∧
        |nuInf - (1 + g / (48 * Real.pi ^ 2))| ≤ C * g ^ 2

end Phi44
