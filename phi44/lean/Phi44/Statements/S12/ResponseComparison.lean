module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Lemma 12.4 (`l.spectral`, paper line 4121): comparison of two lengths
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Phi44

/-- **Lemma 12.4** (`l.spectral`, paper lines 4120–4136, proof 4066–4075).

Paper: *For every momentum and all `0 < R' ≤ R`,
(e.entry) `‖W_R‖ ≤ C g R²`, `‖W_R‖ ≤ (R/R')² ‖W_{R'}‖`,
(e.increment) `‖∂Z_R - ∂Z_{R'}‖² ≤ α_R - α_{R'} ≤ ((R/R')² - 1) ‖W_{R'}‖²/R'²`, and
(e.gradZ) `α_R ≥ 1` and `‖∂Z_R - ∂X‖² ≤ α_R - 1 ≤ C g² R²`.*

Setting: the tuned torus of depth `M` of a tuned flow `T : TunedFlow D g` (`Defs/S9/TunedFlow.lean`): side
`L = Q b^M`, bare mass `λ_M = T.lam M` (`IsTunedMass`, Theorem 8.15, which asserts that it exists and is unique), couplings
`g_j = T.coup M j` and stiffnesses `ν_j = T.nu M j` (coordinates with the masses `t_j = schedAt b M θ j`, `IsFlowCoords`);
`TunedFlowExists.Stmt` makes the quantification non-vacuous. The spin
wave `X = wave k` of momentum `2πk/L`, and the response family `(𝒜_R, Z_R, ∂Z_R)` of e.ZR (`IsResponseFamily`: `Z_R` solves
`(-ℒ + R⁻²)Z_R = 𝒜_R X` in the weak sense with `E[∂Z_R] = ∂X`; it exists and is unique, `ResponseFamily.ExistsUnique.Stmt`).
`W_R = Z_R - α_R X` with `α_R = Re⟨X, Z_R⟩/‖X‖²` (`nonlinearResponse`, `responseCoeff`).

Order of the constants: the setup `D` chosen by
`TunedSetup.Eventually` (`κ` small, which this statement does not use, `b` large, `θ` small, the depth ratio `Q`, the band
constant `C̄` and the walls `K'` large, as in Theorem 8.15), then `C`, then `g` small; `C` does not depend on
`g`, `M`, the momentum or the lengths. The constants of Section 7 and `Λ'`, `ς`, `K` do not occur in the statement (the tuned
torus does not depend on them); the conditions on them are part of the proof's choice of the thresholds on `b`, `θ`, `C̄`, `K'`.

Form of the Lean statement.
* Norms are compared squared, in `[0, ∞]`: `‖W_R‖ ≤ CgR²` is `sqNorm W_R ≤ (CgR²)²`, `‖W_R‖ ≤ (R/R')²‖W_{R'}‖` is
  `sqNorm W_R ≤ (R/R')⁴ sqNorm W_{R'}`. The finiteness of `sqNorm W_{R'}` follows from the first bound, so the `toReal` in the
  second line of (e.increment) is not a junk value.
* `∂Z_R` is the weak gradient `G R` of the family; `∂X` is `waveCoeff k` (constant).
* (e.increment) also gives `α_{R'} ≤ α_R`, which the conversion `ENNReal.ofReal` of the first inequality would hide; it is stated
  (used at lines 4755 and 5296).
* Domains: `‖X‖ > 0` and `X ∈ L²` (the reciprocal in `α_R`) by `ResponseFamily.ExistsUnique.Stmt`; the law is the paper's by
  `FlowDomain.Stmt`. -/
def ResponseComparison.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
    ∀ (k : TorusSite (levelSide D.Q D.b M 0)) (A : ℝ → ℝ) (Z : ℝ → TorusField (levelSide D.Q D.b M 0) → ℂ)
      (G : ℝ → TorusField (levelSide D.Q D.b M 0) → TorusSite (levelSide D.Q D.b M 0) → ℂ),
    IsResponseFamily (spinLaw D.b D.Q M (T.lam M) g) (wave k) (waveCoeff k) A Z G →
    ∀ R R' : ℝ, 0 < R' → R' ≤ R →
      let μ := spinLaw D.b D.Q M (T.lam M) g
      let W := fun R : ℝ => nonlinearResponse μ (wave k) (Z R)
      let α := fun R : ℝ => responseCoeff μ (wave k) (Z R)
      -- e.entry
      sqNorm μ (W R) ≤ ENNReal.ofReal ((C * g * R ^ 2) ^ 2) ∧
      sqNorm μ (W R) ≤ ENNReal.ofReal ((R / R') ^ 4) * sqNorm μ (W R') ∧
      -- e.increment
      sqNormField μ (fun φ x => G R φ x - G R' φ x) ≤ ENNReal.ofReal (α R - α R') ∧ α R' ≤ α R ∧
      α R - α R' ≤ ((R / R') ^ 2 - 1) * (sqNorm μ (W R')).toReal / R' ^ 2 ∧
      -- e.gradZ
      1 ≤ α R ∧ sqNormField μ (fun φ x => G R φ x - waveCoeff k x) ≤ ENNReal.ofReal (α R - 1) ∧
      α R - 1 ≤ C * g ^ 2 * R ^ 2

end Phi44
