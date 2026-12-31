module

public import Phi44.Defs.S8a.Symbols
public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.Growth
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# The Gaussian lemmas of Section 8: Lemmas 8.2, 8.3, 8.7 and 8.9

* `ReferenceSymbols.Stmt` — Lemma 8.2 (`l.symbols`, line 1708).
* `ReferenceTotals.partRef.Stmt`, `ReferenceTotals.partEnergy.Stmt` — Lemma 8.3 (`l.totals`, line 1734), split into the
  statement about the reference (its first paragraph) and the statement about an energy `H` (its second paragraph); they are
  used separately (lines 1779, 2063, 2074, 2219, 2373, 3658, 3702). Its sentence on `ℤ⁴` is `ReferenceTotals.onZ4.Stmt`
  (`Statements/ReferenceZ4`).
* `GaussianStepTerms.Stmt` — Lemma 8.7 (`l.wick`, line 1897).
* `JContraction.partI.Stmt`, `JContraction.partII.Stmt` — Lemma 8.9 (`l.jcontract`, line 1949), its two items.
* `JContraction.anyRate.Stmt` — the contraction of a third derivative at any rate and growth, proved inside the proof of
  Lemma 8.21 (`l.oddstep`, lines 2545–2553).

Conventions (as in Section 7): `b ≥ 3` odd with `[NeZero b]`; a level is given by its side `N` (even); the step from level `m`
(side `b * N'`) to `m + 1` (side `N'`); `|q|²` is `∑_j q_j²`; "`t (L/ℓ_m)² ≥ 1`" is `1 ≤ t N²`. `E_0[·|φ']` (line 1867, at
`s = 0`) is `conditionalLaw b (refQuad b m (b * N') ν t) φ'`: Gaussian with mean `J_m φ'` and covariance `Γ_m`.

Domains. The statements that read `E_0[·|φ']` conclude `HasGibbsDensity` of its potential and the integrability of
what they integrate. The inverses and Gaussian laws at `ν ∈ [1/2, 2]`, `t > 0` are those of positive definite matrices: this is
`ReferenceMatrices.posDef.Stmt`, and the statements on the reference conclude it at their arguments.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix ContDiff

namespace Phi44

/-- **Lemma 8.2** (`l.symbols`, paper lines 1708–1720, proof 1658–1668).

Paper: *Uniformly in `0 ≤ m ≤ M`, `ν ∈ [1/2, 2]`, `t ∈ (0, 1]` and `q`, for `j ∈ {1, 2}`,
`Ĉ_m ≤ C/(|q|² + t)`, `|∂_t Ĉ_m| + |∂_t ∂_ν^j Ĉ_m| ≤ C/(|q|² + t)²`, `|∂_ν^j Ĉ_m| ≤ 2^j j! Ĉ_m`, `𝒟 ≥ c`, `|∂_t 𝒟| ≤ C`,
`∑_k (|ĵ(q + 2πk)| + |∂_t ĵ(q + 2πk)|) ≤ C`, `∂_ν Ĉ_m ≤ 0`, and `∂_ν Ĉ_m = 0` at `q = 0`. On `ℤ⁴` this holds also at `t = 0`.
If `C_m^∞` is the covariance on `ℤ⁴` at mass zero, and `L_m = L/ℓ_m`, then on the torus (e.longline)
`|C_m(0, x) - C_m^∞(0, x)| ≤ C(1 + |x|)(1/L_m + t log(2/t) + 1/(t L_m⁴))`.*

Form of the Lean statement.
* The symbols are the functions `refSymbol`, `refSymbolD`, `jhatSymbol` of a real momentum `q ∈ [-π, π]⁴` (file `Symbols`):
  at the momenta of a torus they are the symbols of the torus (`GaussianReference.alias.Stmt`), and for all `q` those on
  `ℤ⁴` (line 1667). So the first part, for `t ∈ [0, 1]` and `q ≠ 0` if `t = 0`, is the torus statement and the statement on
  `ℤ⁴`, "also at `t = 0`", at once.
* The bounds on `𝒟` and `ĵ` are stated at every `q ∈ [-π, π]⁴` and `t ∈ [0, 1]`, including `q = 0`, `t = 0`, where `refSymbolD`
  and `jhatSymbol` have the values of their smooth extensions (file `Symbols`). Proposition 8.12 differentiates them there
  (lines 2140, 2154–2158), and the integrals over `q` need no exception.
* The derivatives are `deriv`/`iteratedDeriv` of these explicit functions; that the functions are smooth in `(ν, t)` near every
  point read, so that these are true derivatives, is a conclusion (`ContDiffAt`).
* `∂_ν Ĉ_m = 0` at `q = 0` is stated for `t > 0` (at `q = 0` the symbol needs `t > 0`).
* `c, C` are absolute (before `b`). The paper's constants in Section 8 may depend on `b` (line 1655); we state the absolute
  form, which the proof gives (every bound comes from `c ≤ f_0² ≤ 1`, `c(|q|²+t) ≤ A_0 ≤ C`, `A_k ≥ c|k̃|²` and
  `∑_k f_k² = 1`), and which Lemma 8.9 needs: its constants are absolute and its proof uses `Ĉ_m ≤ C(|p|²+t)⁻¹` (line 1991).
* `C_m^∞(0, x)` is `refCovZ4 b m ν (torusLift x)`, at the shortest representative of `x`; the integrability of the symbol at
  mass zero on `[-π, π]⁴`, which makes `refCovZ4` the kernel of `C_m^∞`, is a conclusion (rule of junk values). -/
def ReferenceSymbols.Stmt : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ momentumBox, (0 < t ∨ q ≠ 0) →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => refSymbol b m p.1 p.2 q) (ν, t) ∧
      refSymbol b m ν t q ≤ C / (∑ i, q i ^ 2 + t) ∧
      (∀ j ∈ ({1, 2} : Finset ℕ),
        |deriv (fun t' => refSymbol b m ν t' q) t| +
            |deriv (fun t' => iteratedDeriv j (fun ν' => refSymbol b m ν' t' q) ν) t| ≤
          C / (∑ i, q i ^ 2 + t) ^ 2 ∧
        |iteratedDeriv j (fun ν' => refSymbol b m ν' t q) ν| ≤ 2 ^ j * (j.factorial : ℝ) * refSymbol b m ν t q) ∧
      deriv (fun ν' => refSymbol b m ν' t q) ν ≤ 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ momentumBox,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => refSymbolD b m p.1 p.2 q) (ν, t) ∧
      (∀ k, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => jhatSymbol b m p.1 p.2 q k) (ν, t)) ∧
      c ≤ refSymbolD b m ν t q ∧ |deriv (fun t' => refSymbolD b m ν t' q) t| ≤ C ∧
      ∑ k : Fin 4 → Fin (b ^ m),
          (|jhatSymbol b m ν t q k| + |deriv (fun t' => jhatSymbol b m ν t' q k) t|) ≤ C) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, deriv (fun ν' => refSymbol b m ν' t 0) ν = 0) ∧
    IntegrableOn (refSymbol b m ν 0) momentumBox ∧
    ∀ (N : ℕ) [NeZero N], Even N → ∀ t ∈ Set.Ioc (0 : ℝ) 1, (refCov b m N ν t).PosDef ∧ ∀ x : TorusSite N,
      |refCov b m N ν t 0 x - refCovZ4 b m ν (torusLift x)| ≤
        C * (1 + torusDist 0 x) * (1 / N + t * Real.log (2 / t) + 1 / (t * (N : ℝ) ^ 4))

/-- **Lemma 8.3, first paragraph** (`l.totals`, paper lines 1734–1740, proof 1681–1694).

Paper: *Let `0 ≤ m ≤ M`, `ν ∈ [1/2, 2]` and `t ∈ (0, θ]` with `t(L/ℓ_m)² ≥ 1`. The totals of `C_m⁻¹`, `∂_t C_m⁻¹`,
`∂_ν C_m⁻¹` and `P_m` are `t d_m`, `d_m²`, `0` and `d_m⁴`. For all sites `x` and `y`, `|∂_ν C_m(x,y)| ≤ C`,
`|𝗌(∂_ν C_m⁻¹) + 2d_m²| ≤ C(t² + e^{-cL/ℓ_m})`, `|𝗌(∂_t C_m⁻¹)| + |∂_ν 𝗌(∂_t C_m⁻¹)| ≤ C`. On `ℤ⁴` the same holds with
`e^{-cL/ℓ_m}` replaced by zero, also at `t = 0`.* Here `d_m = (1 + tτ_m)⁻¹` (line 1661).

Form of the Lean statement.
* `t ∈ (0, 1]` in place of `t ∈ (0, θ]` (`θ ≤ 1/2`, line 805): a weaker hypothesis. The paper's constants here come from
  Proposition 7.1 and Lemma 8.2 and are absolute; we state them before `b`.
* `∂_ν C_m(x, y)` is the `deriv` in `ν` of the entry; `∂_ν 𝗌(∂_t C_m⁻¹)` the `deriv` of `ν ↦ 𝗌(∂_t C_m⁻¹(ν, t))`.
* The covariance is positive definite and the derivatives read exist.
* The sentence on `ℤ⁴` is `ReferenceTotals.onZ4.Stmt` (`Statements/ReferenceZ4`). -/
def ReferenceTotals.partRef.Stmt : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
    ∀ (N : ℕ) [NeZero N], Even N → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      1 ≤ t * (N : ℝ) ^ 2 →
      (refCov b m N ν t).PosDef ∧
      (∀ x y : TorusSite N, DifferentiableAt ℝ (fun ν' => refCov b m N ν' t x y) ν ∧
        DifferentiableAt ℝ (fun ν' => (refCov b m N ν' t)⁻¹ x y) ν ∧
        DifferentiableAt ℝ (fun t' => (refCov b m N ν t')⁻¹ x y) t) ∧
      DifferentiableAt ℝ (fun ν' => secondMoment (refInvDerivT b m N ν' t)) ν ∧
      matrixTotal (refCov b m N ν t)⁻¹ = t * (1 + t * tau b m)⁻¹ ∧
      matrixTotal (refInvDerivT b m N ν t) = ((1 + t * tau b m)⁻¹) ^ 2 ∧
      matrixTotal (refInvDerivNu b m N ν t) = 0 ∧
      tensorTotal (quarticProfile b m N ν t) = ((1 + t * tau b m)⁻¹) ^ 4 ∧
      (∀ x y : TorusSite N, |deriv (fun ν' => refCov b m N ν' t x y) ν| ≤ C) ∧
      |secondMoment (refInvDerivNu b m N ν t) + 2 * ((1 + t * tau b m)⁻¹) ^ 2| ≤
        C * (t ^ 2 + Real.exp (-c * N)) ∧
      |secondMoment (refInvDerivT b m N ν t)| +
          |deriv (fun ν' => secondMoment (refInvDerivT b m N ν' t)) ν| ≤ C

/-- **Lemma 8.3, second paragraph** (`l.totals`, paper line 1742, proof 1696–1702).

Paper: *Let `H` be as in Definition 8.1, with `|∂⁴H(φ)| ≤ ε⟦1⟧_{ϱ'}(·; φ)` for all `φ`. Then
`|∂_ν E_{ν,t}[H''(φ_m)]| ≤ Cε⟦1⟧_{ϱ'}` and `|Ψ'(ν) + 𝗌(∂_ν C_m⁻¹)| ≤ C(ε + |\overline{𝖡_ν}|)`.*

Form of the Lean statement.
* "`H` as in Definition 8.1" is `CoordsSetting b m N 1 t H` (with `θ = 1`, a weaker hypothesis than `t ≤ θ`); `ν ∈ [1/2, 2]`.
  Of the averages of Definition 8.1 it asks only for those of `H''`, the only ones read here. The average of `∂⁴H`, which the
  proof uses, exists by the bound on `∂⁴H`; nothing is asked of `∂⁶H`.
* The derivatives in `ν` are asserted to exist (`HasDerivAt`) with the bound: the paper differentiates under the integral.
* `ϱ'` is the rate of Section 7.2, small (`∀ᶠ`); `C` depends on it and comes before `b` (absolute, line 590). -/
def ReferenceTotals.partEnergy.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
    ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ) (H : TorusField N → ℝ), CoordsSetting b m N 1 t H →
    ∀ ε : ℝ, 0 ≤ ε → DerivBound ϱ' 4 H ε → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      (∀ x y : TorusSite N, ∃ D : ℝ, HasDerivAt (fun ν' => refAvgHessian b m N ν' t H x y) D ν ∧
        |D| ≤ C * ε * env ϱ' 1 ![x, y]) ∧
      ∃ D : ℝ, HasDerivAt (coordPsi b m N t H) D ν ∧
        |D + secondMoment (refInvDerivNu b m N ν t)| ≤ C * (ε + |matrixTotal (coordB b m N t H ν)|)

/-- **Lemma 8.9 (i)** (`l.jcontract`, paper lines 1949–1957, proof 1905–1920; used at 1976, 2028–2038, 2161, 2473).

Paper: *Let `0 ≤ m < M`, and consider the chain with the mass `t ≤ b⁻²θ` at level `m`, where `t(L/ℓ_m)² ≥ 1`. Let `F` be a
tensor with `k` indices at level `m`. The constants `C` depend only on `k`, and in the last bound also on `b`. (i) If `k ≥
3` and `|F(φ)| ≤ ε⟦1⟧_{ϱ'}(·; φ)`
for all `φ`, then `|E_0[J_m^{(k)}F(φ) | φ']| ≤ Cb^{4-k}ε⟦1⟧_{2ϱ'}(·; φ')`; the same holds without the growing factors. If
`k = 4`, `F` is invariant under translations and `F̄ = 0`, then `‖J_m^{(4)}F‖ ≤ Cb⁻¹‖F‖`, and `|F| ≤ ε⟦1⟧_{ϱ'}` implies
`|J_m^{(4)}F| ≤ Cb⁻¹ε⟦1⟧_{2ϱ'}`.*

Form of the Lean statement.
* The input rate is any `r ∈ (0, ϱ']`, the output rate stays `2ϱ'`. `r = ϱ'` is the lemma; line 2545 uses the proof at
  `r = ϱ'/2`, `N = 1` with the output rate `2ϱ'` ("by the proof of Lemma 8.9 (i)") and a constant that does not depend on `b`. The
  proof gives this: for `b` large depending on `r`, `J_m` absorbs the factors `e^{-r|x-x_i|}` (lines 1969–1971).
* All `k ≥ 3`, with `C k` depending on `k` (and on `ϱ'`, `r`): it comes after the rates and before `b`, which is large
  (`∀ᶠ b : ℕ in atTop`; "if `b` is large", lines 1969, 1979). One threshold for `b` serves all `k`, since the estimates that need
  `b` large concern single factors. The stiffness `ν ∈ [1/2, 2]` is arbitrary.
* `t ∈ (0, b⁻²]` with `1 ≤ t (b N')²` in place of `t ≤ b⁻²θ` (`θ ≤ 1/2`): a weaker hypothesis.
* A tensor field `F(φ)` has measurable entries (it is a derivative of a smooth function in every use).
* `E_0[·|φ']` is `conditionalLaw b (refQuad b m (b * N') ν t) φ'`; `J_m^{(k)}` is `contractJ`; `b^{4-k}` is a `zpow`. The
  density of `E_0[·|φ']` and the integrability of `J_m^{(k)}F(φ)` are conclusions. -/
def JContraction.partI.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ r ∈ Set.Ioc (0 : ℝ) ϱ', ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧ ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
    ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
    ∀ t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹, 1 ≤ t * ((b * N' : ℕ) : ℝ) ^ 2 →
      (∀ φ' : TorusField N', HasGibbsDensity (conditionalPotential b (refQuad b m (b * N') ν t) φ')) ∧
      (∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 ≤ ε →
        (∀ F : TorusField (b * N') → (Fin k → TorusSite (b * N')) → ℝ, (∀ xs, Measurable fun φ => F φ xs) →
          (∀ φ xs, |F φ xs| ≤ ε * envGrowth r 1 xs φ) →
          ∀ (φ' : TorusField N') (ys : Fin k → TorusSite N'),
            Integrable (fun φ => contractJ b m N' ν t (F φ) ys) (conditionalLaw b (refQuad b m (b * N') ν t) φ') ∧
            |∫ φ, contractJ b m N' ν t (F φ) ys ∂conditionalLaw b (refQuad b m (b * N') ν t) φ'| ≤
              C k * (b : ℝ) ^ ((4 : ℤ) - k) * ε * envGrowth (2 * ϱ') 1 ys φ') ∧
        ∀ F : (Fin k → TorusSite (b * N')) → ℝ, (∀ xs, |F xs| ≤ ε * env r 1 xs) →
          ∀ ys : Fin k → TorusSite N', |contractJ b m N' ν t F ys| ≤
            C k * (b : ℝ) ^ ((4 : ℤ) - k) * ε * env (2 * ϱ') 1 ys) ∧
      ∀ F : (Fin 4 → TorusSite (b * N')) → ℝ, TensorTranslationInvariant F → tensorTotal F = 0 →
        norm4 ϱ' (contractJ b m N' ν t F) ≤ C 4 * (b : ℝ)⁻¹ * norm4 ϱ' F ∧
        ∀ ε : ℝ, (∀ xs, |F xs| ≤ ε * env r 1 xs) →
          ∀ ys, |contractJ b m N' ν t F ys| ≤ C 4 * (b : ℝ)⁻¹ * ε * env (2 * ϱ') 1 ys

/-- **The contraction of a third derivative at any rate and growth** (paper lines 2545–2553, inside the proof of Lemma 8.21,
`l.oddstep`). An intermediate statement (rule 1).

Paper: *By Lemma 8.6 (iii), `∂³E_0[F|φ'] = E_0[J_m^{(3)}∂³F|φ']`. … In general let `r' = min(r, c/(4b))`. … If `b` is large, …
`E_0[e^{N|φ(u)|}|φ'] ≤ C(1 + ∑_{u'}|J_m(u,u')|e^{N|φ'(u')|/2})`. Grouping the sites `z` by the nearest site at level `m + 1`, we
obtain the bound claimed, with the growth `max(½N, 1)` and the rate `br' ≥ min(2r, ϱ'/2)`.*

Form of the Lean statement: a tensor field with three indices and measurable entries, bounded by `ε⟦1⟧_r(·; Nφ)`, has the
contracted conditional mean bounded by `Cε⟦1⟧_{min(2r, ϱ'/2)}(·; max(N/2, 1)φ')`. `b` is large independently of `r` and `N`
(line 2543), and `C` depends on `b`, `r` and `N` (line 2533). The case `r = ϱ'/2`, `N = 1` with a constant that does not depend on
`b` is `JContraction.partI.Stmt`. For a complex `F` (Lemma 8.21) it is applied to the real and imaginary parts. -/
def JContraction.anyRate.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b →
    ∀ r ∈ Set.Ioc (0 : ℝ) (ϱ' / 2), ∀ Ngr : ℝ, 1 ≤ Ngr → ∃ C > (0 : ℝ),
    ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
    ∀ t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹, 1 ≤ t * ((b * N' : ℕ) : ℝ) ^ 2 →
    ∀ ε : ℝ, 0 ≤ ε → ∀ F : TorusField (b * N') → (Fin 3 → TorusSite (b * N')) → ℝ, (∀ xs, Measurable fun φ => F φ xs) →
      (∀ φ xs, |F φ xs| ≤ ε * envGrowth r 1 xs (Ngr • φ)) →
      ∀ φ' : TorusField N', HasGibbsDensity (conditionalPotential b (refQuad b m (b * N') ν t) φ') ∧
        ∀ ys : Fin 3 → TorusSite N',
          Integrable (fun φ => contractJ b m N' ν t (F φ) ys) (conditionalLaw b (refQuad b m (b * N') ν t) φ') ∧
          |∫ φ, contractJ b m N' ν t (F φ) ys ∂conditionalLaw b (refQuad b m (b * N') ν t) φ'| ≤
            C * ε * envGrowth (min (2 * r) (ϱ' / 2)) 1 ys (max (Ngr / 2) 1 • φ')

/-- **Lemma 8.9 (ii)** (`l.jcontract`, paper lines 1958–1963, proof 1922–1939).

Paper: *Let `k = 2`, let `F` be invariant under translations with `F̄ = 0` and `sup_x ∑_y e^{ϱ'|x-y|}|F(x,y)| ≤ ε`, and
`F' = J_m* F J_m`. Then `sup_{x'} ∑_{y'} e^{ϱ'|x'-y'|}|F'(x',y')| ≤ Cbε`. If also `F` has the symmetries of the lattice and
`𝗌(F) = 0`, then this is at most `Cb^{-3/2}ε`, and `|𝗌(F')| ≤ Ct²ε`.* (`C` depends only on `k = 2`, and in the last bound
also on `b`.)

Form of the Lean statement: as for part (i) (`C` after `ϱ'`); the constant `C'` of the last bound comes after `b`. -/
def JContraction.partII.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], Odd b → ∃ C' > (0 : ℝ),
    ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
    ∀ t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹, 1 ≤ t * ((b * N' : ℕ) : ℝ) ^ 2 →
    ∀ (ε : ℝ) (F : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ),
      MatrixTranslationInvariant F → matrixTotal F = 0 →
      (∀ x, ∑ y, Real.exp (ϱ' * torusDist x y) * |F x y| ≤ ε) →
      (∀ x', ∑ y', Real.exp (ϱ' * torusDist x' y') *
          |((refJ b m N' ν t)ᵀ * F * refJ b m N' ν t) x' y'| ≤ C * b * ε) ∧
      (MatrixLatticeSymmetric F → secondMoment F = 0 →
        (∀ x', ∑ y', Real.exp (ϱ' * torusDist x' y') *
            |((refJ b m N' ν t)ᵀ * F * refJ b m N' ν t) x' y'| ≤ C * ((b : ℝ) ^ 3)⁻¹.sqrt * ε) ∧
        |secondMoment ((refJ b m N' ν t)ᵀ * F * refJ b m N' ν t)| ≤ C' * t ^ 2 * ε)

/-- **Lemma 8.7** (`l.wick`, paper lines 1897–1908, proof 1846–1866).

Paper: *Up to constants, `E_0[V_2|φ'] = ½b²νr_m⟨φ', ∂_t C_{m+1}⁻¹ φ'⟩` and
`E_0[V_4|φ'] = (ν²g_m/4) ∑_x (h'(x)⁴ - 6𝒞_{m+1}(x,x)h'(x)²)`, and the second has averaged Hessian zero and fourth derivative
`6ν²g_m P_{m+1}`. The function `var_0(V_4|φ')` is a polynomial of degree six in `φ'`, and the averages of its derivatives of
the orders 2, 4 and 6 are `ν⁴g_m²` times `12𝒮_m`, `-2N_m` and `∂⁶ ∑_{x,y} D^{(1)}_m(x,y) h'(x)³h'(y)³`. The averaged Hessian
of `cov_0(Q_1, V_4|φ')` has the total `⅓ b²g_mβ_m d_{m+1}²`, and the first coefficient of the flow is
`β_m = 9ν²L⁻⁴ ∑_{x,y} D^{(2)}_m(x,y)`.*

Form of the Lean statement.
* The lemma is Gaussian: it is stated for every stiffness `ν ∈ [1/2, 2]`, every mass `t ∈ (0, b⁻²]` with `t(L/ℓ_m)² ≥ 1` (the
  conditions that `t = t_m` of a stop with `m < n` satisfies, so that the reference is that of Proposition 7.1 at both levels)
  and all numbers `r = r_m`, `g = g_m`; the paper states it in the setting of line 1855 (`ν = ν_m`, `t = t_m`), a special case.
* `h' = J_{0,m+1}φ'`; the averages are under the reference at level `m + 1`, `refLaw b (m+1) N' ν (b²t)` (line 1869: "the
  value under `E` at `φ' = φ_{m+1}`"); `d_{m+1} = (1 + b²tτ_{m+1})⁻¹`; `L⁴` is the number `(b^{m+1}N')⁴` of sites at level 0.
* `var_0(V_4|φ')` and `cov_0(Q_1, V_4|φ')` are `jointCumulant` of the law `E_0[·|φ']` with two entries.
* "Up to constants": `∃` a constant, for all `φ'`. "A polynomial of degree six": `MvPolynomial` of total degree at most 6
  whose evaluation is the function.
* Domains: the law `E_0[·|φ']` has a density, the moments in the two cumulants exist, `C_{m+1}` is positive
  definite,
  `cov_0(Q_1, V_4|·)` is smooth, and the averaged derivatives are integrable. -/
def GaussianStepTerms.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ m : ℕ,
  ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹, 1 ≤ t * ((b * N' : ℕ) : ℝ) ^ 2 → ∀ r g : ℝ,
    let μ₀ := fun φ' : TorusField N' => conditionalLaw b (refQuad b m (b * N') ν t) φ'
    let V₄ := quarticPart b m (b * N') ν t g
    let Q₁ := massQuad b m (b * N') ν t
    let t' := (b : ℝ) ^ 2 * t
    let ref' := refLaw b (m + 1) N' ν t'
    let J' := condMean b 0 (m + 1) N' ν t'
    let var₀ := fun φ' => jointCumulant (μ₀ φ') ![V₄, V₄]
    let cov₀ := fun φ' => jointCumulant (μ₀ φ') ![Q₁, V₄]
    -- the domains
    ((refCov b m (b * N') ν t).PosDef ∧ (refCov b (m + 1) N' ν t').PosDef ∧
      (∀ φ', HasGibbsDensity (conditionalPotential b (refQuad b m (b * N') ν t) φ') ∧
        HasJointMoments (μ₀ φ') ![V₄, V₄] ∧ HasJointMoments (μ₀ φ') ![Q₁, V₄]) ∧
      ContDiff ℝ ∞ cov₀ ∧
      (∀ x y, Integrable (fun φ' => hessian (quarticPart b (m + 1) N' ν t' g) φ' x y) ref' ∧
        Integrable (fun φ' => hessian var₀ φ' x y) ref' ∧ Integrable (fun φ' => hessian cov₀ φ' x y) ref') ∧
      (∀ xs, Integrable (fun φ' => derivEntry 4 var₀ φ' xs) ref') ∧
      ∀ xs, Integrable (fun φ' => derivEntry 6 var₀ φ' xs) ref') ∧
    (∃ c : ℝ, ∀ φ', ∫ φ, ν * r * Q₁ φ ∂μ₀ φ' =
      1 / 2 * (b : ℝ) ^ 2 * ν * r * (φ' ⬝ᵥ (refInvDerivT b (m + 1) N' ν t' *ᵥ φ')) + c) ∧
    (∃ c : ℝ, ∀ φ', ∫ φ, V₄ φ ∂μ₀ φ' = quarticPart b (m + 1) N' ν t' g φ' + c) ∧
    (∀ x y, ∫ φ', hessian (quarticPart b (m + 1) N' ν t' g) φ' x y ∂ref' = 0) ∧
    (∀ φ' xs, derivEntry 4 (quarticPart b (m + 1) N' ν t' g) φ' xs =
      6 * ν ^ 2 * g * quarticProfile b (m + 1) N' ν t' xs) ∧
    (∃ p : MvPolynomial (TorusSite N') ℝ, p.totalDegree ≤ 6 ∧ ∀ φ', var₀ φ' = MvPolynomial.eval φ' p) ∧
    (∀ x y, ∫ φ', hessian var₀ φ' x y ∂ref' = ν ^ 4 * g ^ 2 * (12 * stepS b m N' ν t x y)) ∧
    (∀ xs, ∫ φ', derivEntry 4 var₀ φ' xs ∂ref' = ν ^ 4 * g ^ 2 * (-2 * stepN b m N' ν t xs)) ∧
    (∀ xs, ∫ φ', derivEntry 6 var₀ φ' xs ∂ref' = ν ^ 4 * g ^ 2 *
      derivEntry 6 (fun ψ : TorusField N' => ∑ x, ∑ y, stepDecrease b m N' ν t 1 x y *
        (J' *ᵥ ψ) x ^ 3 * (J' *ᵥ ψ) y ^ 3) 0 xs) ∧
    matrixTotal (Matrix.of fun x y => ∫ φ', hessian cov₀ φ' x y ∂ref') =
      1 / 3 * (b : ℝ) ^ 2 * g * betaCoef b m N' ν t * ((1 + t' * tau b (m + 1))⁻¹) ^ 2 ∧
    betaCoef b m N' ν t =
      9 * ν ^ 2 * (((b ^ (m + 1) * N' : ℕ) : ℝ) ^ 4)⁻¹ * ∑ x, ∑ y, stepDecrease b m N' ν t 2 x y

end Phi44
