module

public import Phi44.Defs.S8a.StepObjects
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proposition 8.12 (`p.coef`, paper line 2115): the two coefficients
-/

@[expose] public section

open Filter
open scoped Topology

namespace Phi44

/-- **Proposition 8.12** (`p.coef`, paper lines 2115–2125, proof 2061–2113).

Paper: *Let `β_* = 9 log b/(8π²)`. There are constants `c, C > 0` such that for every stop `(n, θ')`, every `m < n` and every
`ν_m ∈ [3/4, 5/4]`
`|β_m - β_*| + |β'_m/ν_m - 3 log b/(128π⁴)| ≤ C(ℓ_m^{-c} + (ℓ_m/ℓ_n)^c)`.
If `m ≥ 1`, let `N'_{m-1}` be the tensor `N_{m-1}` of the torus of side `L/b` at the same stiffness `ν_m` and mass `t_m`. Then,
in the norm (e.norm4), `‖N_m - N'_{m-1}‖ ≤ C ℓ_m^{-c}`. As functions of the stiffness in `[3/4, 5/4]`, `N_m` and `N'_{m-1}` are
Lipschitz in this norm with the constant `C`.*

Form of the Lean statement.
* `β_m`, `β'_m`, `N_m` are `betaCoef`, `betaPrimeCoef`, `stepN` for the step from level `m` (side
  `b * levelSide Q b M (m+1)`) to level `m + 1` (side `N' = levelSide Q b M (m+1)`) of the torus of depth `M`, at the stiffness
  `ν` and the scheduled mass `t_m = s.sched m` (line 1795: "With `ν = ν_m` and `t = t_m`"). The paper's `ν_m` is any number of
  `[3/4, 5/4]` here (no energy enters), so the statement quantifies over `ν`.
* `N'_{m-1}` is `stepN b (m - 1) N' ν t_m`: the convention of Section 7 for the primed objects (line 727: level `m - 1` of the
  torus of side `L/b`, at the same stiffness and mass), whose level `m` has the same side `N'` as the level `m + 1` of the
  torus of side `L`.
* `ℓ_m^{-c} = (b^m)^{-c}` and `(ℓ_m/ℓ_n)^c` with real powers; the norm (e.norm4) is `norm4 ϱ'`.
* Order of the constants (paper lines 1661, 592; constants report: "c, C use reference and fixed b, θ, Q; uniform in g, A, K',
  levels and stiffness"): the rate `ϱ'` of the norm, `b` (large, odd), `θ` (small), the even ratio `Q = L/ℓ_M` with
  `Q² ≥ b²/θ`; then `c`, `C`; then the depth `M`, the stop, the level `m < n` and the stiffnesses. No `g`, `K`, `A`, `K'`
  enter: the coefficients are Gaussian (line 1797). The remaining constants of Definition 7.3 do not enter either; the
  statement holds for all small `ϱ'`, which is stronger than for the chosen one.
* Inputs of the proof on `ℤ⁴` at mass zero. The statement is about the torus and is unchanged; its proof
  (Steps 2, 4, 5, lines 2138–2178) compares with the reference on `ℤ⁴` at mass zero. These inputs are the statements of
  `S7` on `ℤ⁴` (fix-s7a, not duplicated here): `ReferenceZ4.limit.Stmt` (the kernels on `ℤ⁴`, including `t = 0`, are the
  limits of the torus kernels), `GaussianReference.onZ4.Stmt` (Proposition 7.1 on `ℤ⁴` for `t ∈ [0, 1]`: `J_{0,m}1`,
  `∂_tC_m⁻¹ = ℓ_m⁻²J_{0,m}*J_{0,m}`, the decay bounds) and `ConsecutiveLevels.onZ4.Stmt` (Proposition 7.2 on `ℤ⁴`); and the
  `ℤ⁴` part of Lemma 8.3 at mass zero (line 1740: `\overline{P_{k+1}} = 1`, `𝗌(∂_νC_{k+1}⁻¹) = -2`, used at line 2140), which
  belongs to `l.totals` of `S8a`: `ReferenceTotals.onZ4.Stmt` (`Statements/S8a/ReferenceZ4.lean`, fix-s8a), with
  `ReferenceKernels.massDerivative.Stmt` (`∂_tJ_{0,m}`, `∂_tΓ_m` on `ℤ⁴`, line 2164), `ReferenceKernels.massDerivativePeriodized.Stmt`
  (torus kernels as periodisations, Step 4) and `StepKernels.onZ4.Stmt` (e.decrease on `ℤ⁴`, Step 5, line 2170).
* Domain. `β_m` and `β'_m` are quotients (`betaCoef`, `betaPrimeCoef`, lines 1797–1800) with
  the denominators `\overline{P_{m+1}} = d_{m+1}⁴`, `-𝗌(∂_ν C_{m+1}⁻¹)` and (inside `𝗉_{m+1}`) `\overline{∂_t C_{m+1}⁻¹} = d_{m+1}²`,
  all at `(ν, b²t_m) = (ν, t_{m+1})` (`Stop.sched_succ`) on the side `N'`. The first part of the conclusion asserts that the
  three are positive at every stiffness of the statement, so the coefficients bounded there are the paper's and not values of
  a division by zero. They are `StepCoefficientDomains.Stmt` (`Statements/Foundations/S8a/CoefficientDomains.lean`, at
  `s.sched (m + 1) = b² s.sched m` by `Stop.sched_succ`), a consequence of Lemma 8.3 (`ReferenceTotals.partRef.Stmt`, lines
  1736–1738: the totals are `d_{m+1}⁴`, `d_{m+1}²`, and `-𝗌(∂_ν C_{m+1}⁻¹) ≥ 2d_{m+1}² - C(t_{m+1}² + e^{-cN'}) > 0` for small
  `θ`). They are written here at the literal argument `b² s.sched m` of `betaCoef`, `betaPrimeCoef`.
* Step 5 of the proof (display 2110, the lattice sum over an annulus with both radii variable, error `O(1)`) uses the
  background `CoefficientAnnulus.Stmt` (`Statements/Foundations/S8a/CoefficientAnnulus.lean`). -/
def FlowCoefficients.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
    (∀ ν ∈ Set.Icc (3 / 4 : ℝ) (5 / 4),
      -- the denominators of `β_m`, `β'_m` are positive
      0 < tensorTotal (quarticProfile b (m + 1) (levelSide Q b M (m + 1)) ν ((b : ℝ) ^ 2 * s.sched m)) ∧
      0 < matrixTotal (refInvDerivT b (m + 1) (levelSide Q b M (m + 1)) ν ((b : ℝ) ^ 2 * s.sched m)) ∧
      0 < -secondMoment (refInvDerivNu b (m + 1) (levelSide Q b M (m + 1)) ν ((b : ℝ) ^ 2 * s.sched m)) ∧
      |betaCoef b m (levelSide Q b M (m + 1)) ν (s.sched m) - 9 * Real.log b / (8 * Real.pi ^ 2)| +
        |betaPrimeCoef b m (levelSide Q b M (m + 1)) ν (s.sched m) / ν - 3 * Real.log b / (128 * Real.pi ^ 4)| ≤
        C * (((b : ℝ) ^ m) ^ (-c) + ((b : ℝ) ^ m / (b : ℝ) ^ s.n) ^ c)) ∧
    (1 ≤ m → ∀ ν ∈ Set.Icc (3 / 4 : ℝ) (5 / 4),
      norm4 ϱ' (fun xs => stepN b m (levelSide Q b M (m + 1)) ν (s.sched m) xs -
          stepN b (m - 1) (levelSide Q b M (m + 1)) ν (s.sched m) xs) ≤ C * ((b : ℝ) ^ m) ^ (-c)) ∧
    (∀ ν₁ ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), ∀ ν₂ ∈ Set.Icc (3 / 4 : ℝ) (5 / 4),
      norm4 ϱ' (fun xs => stepN b m (levelSide Q b M (m + 1)) ν₁ (s.sched m) xs -
          stepN b m (levelSide Q b M (m + 1)) ν₂ (s.sched m) xs) ≤ C * |ν₁ - ν₂| ∧
      (1 ≤ m → norm4 ϱ' (fun xs => stepN b (m - 1) (levelSide Q b M (m + 1)) ν₁ (s.sched m) xs -
          stepN b (m - 1) (levelSide Q b M (m + 1)) ν₂ (s.sched m) xs) ≤ C * |ν₁ - ν₂|))

end Phi44
