module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.Growth
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# The fitted equation and the energy at every field: Lemmas 8.4 and 8.5

* `FittedEquation.Stmt` — Lemma 8.4 (`l.fit`, line 1769).
* `EnergyExpansion.Stmt` — Lemma 8.5 (`l.expand`, line 1821).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace Phi44

/-- **Lemma 8.4** (`l.fit`, paper lines 1769–1776, proof 1714–1720).

Paper: *There is `ε_0 > 0` such that the following holds. Let `m`, `t` and `H` be as in Definition 8.1, and suppose that for
some `ν_* ∈ [3/4, 5/4]` and all fields `φ`, `|𝖡_{ν_*}| ≤ ε_0⟦1⟧_{ϱ'}` and `|∂⁴H(φ)| ≤ ε_0⟦1⟧_{ϱ'}(·; φ)`. Then `Ψ` is
continuously differentiable on `[1/2, 2]` with `Ψ' ≥ 1/2`, and `H` has unique coordinates with mass `t`.*

Form of the Lean statement.
* Constants: `ϱ'` (Section 7.2), then `b`, then `θ` small (the proof uses `t ≤ θ` to make `d_m² ≥ 3/4` and `θ²` small, and
  `t N² ≥ 1` with `t ≤ θ` to make `e^{-cN}` small), then `ε_0` (line 1655: thresholds after the constants).
* "`m`, `t`, `H` as in Definition 8.1" is `CoordsSetting b m N θ t H`, part of `IsCoords`, together with the premise after it:
  `H` is a function "for which the averages below exist" (line 1688), and the average of `∂⁶H` is read at the fitted stiffness,
  a zero of `Ψ`. So the sixth derivative is asked to be integrable at every zero of `Ψ` in `[1/2, 2]` and nowhere else; the proof
  finds the zero (from `H''` and the bound on `∂⁴H`) before it uses this premise. The integrability of `∂⁴H` follows from its
  bound.
* "`Ψ` continuously differentiable on `[1/2, 2]` with `Ψ' ≥ 1/2`": a function `Ψ'` continuous on `[1/2, 2]` which is the
  derivative of `Ψ` within `[1/2, 2]` at every point and is at least `1/2`.
* "Unique coordinates": `∃!` triple `(ν, r, g)` with `IsCoords` (which contains `ν ∈ [1/2, 2]`). -/
def FittedEquation.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ) (H : TorusField N → ℝ), CoordsSetting b m N θ t H →
    (∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, coordPsi b m N t H ν = 0 → ∀ xs : Fin 6 → TorusSite N,
      Integrable (fun φ => derivEntry 6 H φ xs) (refLaw b m N ν t)) →
    ∀ ν₀ ∈ Set.Icc (3 / 4 : ℝ) (5 / 4),
      (∀ x y, |coordB b m N t H ν₀ x y| ≤ ε₀ * env ϱ' 1 ![x, y]) → DerivBound ϱ' 4 H ε₀ →
      (∃ Ψ' : ℝ → ℝ, ContinuousOn Ψ' (Set.Icc (1 / 2) 2) ∧ ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
        HasDerivWithinAt (coordPsi b m N t H) (Ψ' ν) (Set.Icc (1 / 2) 2) ν ∧ 1 / 2 ≤ Ψ' ν) ∧
      ∃! c : ℝ × ℝ × ℝ, IsCoords b m N θ t H c.1 c.2.1 c.2.2

/-- **Lemma 8.5** (`l.expand`, paper lines 1821–1831, proof 1769–1789).

Paper: *Let `H_m` have coordinates `(ν_m, r_m, g_m)` with mass `t`, with `0 < g_m ≤ 1`, remainder at most `K'g_m²` and
`|r_m| ≤ K'g_m²`. Let `J_{0,m}`, `𝒞_m` and `E_{ν_m,t}` be those of the chain at stiffness `ν_m` and mass `t`. Then
`H_m(φ) - H_m(0) = ½⟨φ, C_m⁻¹(ν_m,t)φ⟩ + (ν_m²g_m/4) ∑_x ((J_{0,m}φ)(x)⁴ - 6𝒞_m(x,x)(J_{0,m}φ)(x)²) + V_r(φ)`, where for
`1 ≤ k ≤ 8` and all fields `φ`, with `C` independent of `K'`, `|∂^k V_r(φ)| ≤ CK'g_m²⟦1⟧_{ϱ'}(·; φ)` and
`|H_m''(φ) - C_m⁻¹(ν_m, t)| ≤ C(1 + K'g_m)g_m⟦1⟧_{ϱ'}(·; φ)`.*

Form of the Lean statement.
* The displayed identity defines `V_r`: `expandRemainder b m N ν t g H`. The lemma is the two bounds.
* Constants: `ϱ'`, then `b`, then `C` (Section 8 allows `b`, line 1655), before `θ` and `K'` (`C` independent of `K'`).
  `θ ∈ (0, 1]` only bounds the mass (`t ≤ θ` in `IsCoords`; the paper has `θ ≤ 1/2`, and Propositions 7.1 and 8.3, which the
  proof uses, hold for `t ≤ 1`); the remainder premise `RemainderLE … θ …` contains `θ ≤ 1/2`, the paper's range (line 1655),
  so the lemma says something only for `θ ≤ 1/2`; `K' ≥ 0` is arbitrary. The lemma applies to any energy with coordinates,
  not only to the energies `H_m` of the flow (the proof uses nothing else).
* `C_m(ν, t)` is positive definite, so `C_m⁻¹` is its inverse. -/
def EnergyExpansion.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∃ C > (0 : ℝ),
    ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ K' : ℝ, 0 ≤ K' →
    ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ) (H : TorusField N → ℝ) (ν r g : ℝ),
      IsCoords b m N θ t H ν r g → 0 < g → g ≤ 1 → RemainderLE b m N ϱ' θ t H ν r g (K' * g ^ 2) →
      |r| ≤ K' * g ^ 2 →
      (refCov b m N ν t).PosDef ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 8 → DerivBound ϱ' k (expandRemainder b m N ν t g H) (C * K' * g ^ 2)) ∧
      ∀ (φ : TorusField N) (x y : TorusSite N),
        |hessian H φ x y - (refCov b m N ν t)⁻¹ x y| ≤ C * (1 + K' * g) * g * envGrowth ϱ' 1 ![x, y] φ

end Phi44
