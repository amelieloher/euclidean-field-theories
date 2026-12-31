module

public import Phi44.Defs.S1011.Spectral
public import Phi44.Defs.S1011.Domains
public import Phi44.Defs.S9.TunedFlow

/-!
# Theorem 10.1 (`t.cov`, paper line 3049): covariance; and the identification `ν_m → ν_∞` (proof of Theorem A)
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44

/-- **Theorem 10.1** (`t.cov`, paper `phi44.tex` lines 3049–3058, proofs 2988–3051 and 3102–3160, *Covariance*).

Paper (with lines 3042–3046: `g` sufficiently small, the constants of Section 9; `φ` the critical field,
`G(x) = E[φ(0)φ(x)]`, `Ĝ` the function of Theorem 9.4 extended `2π`-periodically, `g_m`, `ν_m` the limits of Proposition
9.5; bounds in a momentum `p` are for `p ∈ [-π, π]⁴`; `i(p)` the level with `b⁻¹ ≤ ℓ_i|p| < 1`, `0` if `|p| ≥ b⁻¹`):
*For almost every `p`, `|ω(p)Ĝ(p) - ν_{i(p)}⁻¹| ≤ C g_{i(p)}²`, and for `m ≥ 0` and `ℓ_m ≤ |x| < ℓ_{m+1}`,
`|G(x) - ν_m⁻¹G₀(x)| ≤ C g_m² |x|⁻²`.*

Form of the Lean statement.
* **Shared objects.** `G = twoPoint g`, `G₀ = latticeGreen`, `ω = latticeSymbol` (Part I); `g_m = T.critG m`,
  `ν_m = T.critNu m` for every `T : TunedFlow D g` (the limits of Proposition 9.5 are fields of `TunedFlow`, with
  their `Tendsto` property; no `limUnder`); `i(p) = momentumLevel b |p|`; `ℓ_m = b^m`; `|x|`, `|p|`
  Euclidean. The bounds are asserted for every `T` (all have the same limits, since the tuned masses and coordinates are
  unique); `TunedFlowExists.Stmt` makes this non-vacuous.
* `Ĝ` is any version of the spectral density (`IsCriticalSpectralDensity`); the first bound is an almost-everywhere bound,
  so it does not depend on the version. Existence: Theorem 9.4 (v) (`CriticalPoint.Stmt`).
* The statement reads `twoPoint g` (through `criticalLaw g` and `criticalMass g`) and `latticeGreen`; it
  concludes `CriticalFieldDefined g` (Theorem 9.4 and the free-state backgrounds at line 2748), outside the quantifier
  over `T`.
* **Order of the constants**: the setup of the tuned tori in the order of
  `TunedSetup.Eventually` (`κ`, which no object here uses, then `b` large and odd, `θ` small, the even ratio `Q`, `C̄`, `K'`
  large), then `C`, then `g` small. `C` does not depend on `g`, `T`, `p`, `m`, `x` (one `C` for all annuli, line 3101). The
  constants of Section 7 that the tuned tori do not depend on are chosen in the proof. -/
def CriticalCovariance.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    CriticalFieldDefined g ∧ ∀ T : TunedFlow D g,
    (∀ Ghat : (Fin 4 → ℝ) → ℝ, IsCriticalSpectralDensity g Ghat →
      ∀ᵐ p : Fin 4 → ℝ, p ∈ brillouinZone →
        |latticeSymbol p * Ghat p - (T.critNu (momentumLevel D.b (euclidNorm p)))⁻¹| ≤
          C * T.critG (momentumLevel D.b (euclidNorm p)) ^ 2) ∧
    ∀ (m : ℕ) (x : Site), D.ell m ≤ siteNorm x → siteNorm x < D.ell (m + 1) →
      |twoPoint g x - latticeGreen x / T.critNu m| ≤ C * T.critG m ^ 2 / siteNorm x ^ 2

/-- **Intermediate statement** (proof of Theorem A, paper lines 3239–3252; also used
for the proof of Theorem 14.1): the stiffnesses `ν_m` of the critical flow converge to the stiffness
`ν_∞ = lim_{|x|→∞} (4π²|x|²G(x))⁻¹` of Theorem A (`stiffness g`, Part I), and that limit exists and is positive.

Paper. Proposition 9.5 defines `ν_∞` as `lim_m ν_m` (line 2921); Theorem A (line 124) uses `ν_∞` in (e.two). The proof of
Theorem A (line 3244): by Theorem 10.1, `G(x) = ν_m⁻¹G₀(x) + O(g_m²|x|⁻²)` for `ℓ_m ≤ |x| < ℓ_{m+1}`; with
`G₀(x) = (4π²|x|²)⁻¹(1 + O(|x|⁻²))` (e.G0asym) and `ν_m → ν_∞`, `g_m → 0` (Proposition 9.5), `4π²|x|²G(x) → ν_∞⁻¹` as
`|x| → ∞`. Uses `CriticalCovariance.Stmt`, Proposition 9.5 and the background e.G0asym.

Form. For every `T : TunedFlow D g`: `T.critNu m → stiffness g`. Theorems B, C, Corollary 1.2, Theorem 11.8, Theorem 14.1 and
Section 13 use the flow's `ν_∞`; with this statement they are written with `stiffness g` (one object, rule 3). Any number
that Proposition 9.5 calls `ν_∞` (a limit of `T.critNu`) equals `stiffness g` by uniqueness of limits.
`stiffness g` reads `twoPoint g`, hence `criticalLaw g` and `criticalMass g`; the statement concludes `CriticalFieldDefined g`
(the critical field and its second moments are the paper's, by Theorem 9.4 and the free-state backgrounds at line 2748)
and the existence and positivity of the limit defining `stiffness g` (`StiffnessDefined g`), outside the quantifier
over `T`. Order of the constants: the setup
(`TunedSetup.Eventually`), then `g` small; no other constant. -/
def FlowStiffnessEq.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
    CriticalFieldDefined g ∧ StiffnessDefined g ∧
      ∀ T : TunedFlow D g, Tendsto T.critNu atTop (𝓝 (stiffness g))

end Phi44
