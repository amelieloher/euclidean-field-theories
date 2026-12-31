module

public import Phi44.Defs.S7.ReferenceZ4
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Basic

/-!
# The Gaussian reference on `ℤ⁴`: Propositions 7.1 and 7.2 there (paper lines 790–792, 1667–1669)

* `ReferenceZ4.limit.Stmt` (background): the definitions of `Defs/ReferenceZ4` are the paper's limits.
* `GaussianReference.onZ4.Stmt`: Proposition 7.1 on `ℤ⁴`, for `t ∈ [0, 1]`.
* `ConsecutiveLevels.onZ4.Stmt`: Proposition 7.2 on `ℤ⁴`, for `t ∈ [0, 1]`.

`e.alias` on `ℤ⁴` holds by definition (the kernels are defined by their symbols); its content is the integrability of the
symbols, `ReferenceZ4Integrable`, which the first two statements conclude. "With the same constants" (line 790): the statements
on `ℤ⁴` have their own `c`, `C` (and `C(b)`); every clause is monotone (true for smaller `c` and larger `C`), so a user takes
the minimum of the `c` and the maximum of the `C` of the torus and `ℤ⁴` statements.
-/

@[expose] public section

open scoped Matrix Topology
open Filter MeasureTheory

namespace Phi44

/-- **Background** (paper line 790: "The reference chain is also defined on `ℤ⁴`, as the limit `L → ∞` at fixed `ν`, `t` and `m`,
and at `t = 0` as the limit `t → 0` after `L → ∞` … for `t > 0` the Fourier sums converge to integrals, and as `t → 0` these
converge by dominated convergence, since `Ĉ_m ≤ C/ω` is integrable and the other symbols are bounded"; line 1669: "A
convolution on a torus whose symbol is the restriction of a symbol on `ℤ⁴` has as kernel the periodisation of the kernel on
`ℤ⁴`"). Not a numbered statement. It certifies the definitions of `Defs/ReferenceZ4`. For odd `b ≥ 3`,
`ν ∈ [1/2, 2]` and every level `m`:
* the symbols are integrable on `[-π, π]⁴` for `t ∈ [0, 1]`;
* for `t ∈ (0, 1]` and every even side `N`, the matrices of the torus are the periodisations of the kernels on `ℤ⁴`
  (absolutely summable: `HasSum`), so the kernels on `ℤ⁴` are their limits `L → ∞`: `C_m`, `C_m⁻¹` (convolutions, evaluated
  at a difference of lifts), `Γ_m`, `J_m` (at level `m` of side `b N`) and `J_{i,m}`, `i ≤ m`;
* the kernels at `t = 0` are the limits `t → 0+` of those at `t > 0`.
`torusLift` is the shortest representative in `ℤ⁴` (`S8a/Symbols`); any lift gives the same sums. -/
def ReferenceZ4.limit.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ReferenceZ4Integrable b m ν t) ∧
    (∀ (N : ℕ) [NeZero N], Even N → ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (∀ x y : TorusSite N,
        HasSum (fun v : Site => refCovKernelZ4 b m ν t (torusLift x - torusLift y + (N : ℤ) • v)) (refCov b m N ν t x y)) ∧
      (∀ x y : TorusSite N,
        HasSum (fun v : Site => refInvZ4 b m ν t (torusLift x - torusLift y + (N : ℤ) • v)) ((refCov b m N ν t)⁻¹ x y)) ∧
      (∀ x y : TorusSite (b * N),
        HasSum (fun v : Site => refGammaZ4 b m ν t (torusLift x + ((b * N : ℕ) : ℤ) • v) (torusLift y))
          (refGamma b m N ν t x y)) ∧
      (∀ (x : TorusSite (b * N)) (y : TorusSite N),
        HasSum (fun v : Site => refJZ4 b m ν t (torusLift x + ((b * N : ℕ) : ℤ) • v) (torusLift y)) (refJ b m N ν t x y)) ∧
      ∀ i ≤ m, ∀ (x : TorusSite (b ^ (m - i) * N)) (y : TorusSite N),
        HasSum (fun v : Site => condMeanZ4 b i m ν t (torusLift x + ((b ^ (m - i) * N : ℕ) : ℤ) • v) (torusLift y))
          (condMean b i m N ν t x y)) ∧
    ∀ x y : Site,
      Tendsto (fun t => refCovKernelZ4 b m ν t x) (𝓝[>] 0) (𝓝 (refCovKernelZ4 b m ν 0 x)) ∧
      Tendsto (fun t => refInvZ4 b m ν t x) (𝓝[>] 0) (𝓝 (refInvZ4 b m ν 0 x)) ∧
      Tendsto (fun t => refGammaZ4 b m ν t x y) (𝓝[>] 0) (𝓝 (refGammaZ4 b m ν 0 x y)) ∧
      Tendsto (fun t => refJZ4 b m ν t x y) (𝓝[>] 0) (𝓝 (refJZ4 b m ν 0 x y)) ∧
      ∀ i ≤ m, Tendsto (fun t => condMeanZ4 b i m ν t x y) (𝓝[>] 0) (𝓝 (condMeanZ4 b i m ν 0 x y))

/-- **Proposition 7.1 on `ℤ⁴`** (paper line 790 with lines 614–635; uses 1603, 1650, 2072–2078, 2094–2100, 2858–2866).

Paper: *Propositions 7.1 and 7.2 … hold there [on `ℤ⁴`, for `t ≥ 0`] with the same constants.*

Form of the Lean statement (each clause is that of `GaussianReference.Stmt`, read on `ℤ⁴`):
* `ReferenceZ4Integrable` and the differentiability in `ν` (the kernels and derivatives read are the paper's).
* `e.refform` on `ℤ⁴` is a comparison of symbols: `c(ω(q) + t) ≤ Ĉ_m(q)⁻¹ ≤ C(ω(q) + t)` on `[-π, π]⁴` (`q ≠ 0` if `t = 0`).
* `e.refdecay`, `e.profile`, `e.refgamma`: the bounds of the torus with `|x - y| = siteNorm (x - y)` and the site `s y` as
  `(s : ℤ) • y`; `∂_t` is the derivative within `[0, ∞)` (one-sided at `t = 0`), `∂_ν` the derivative.
* `e.refcov` holds without the infrared condition (on `ℤ⁴`, `L = ∞`).
* `J_{0,m} 1 = ℓ_m⁻¹(1 + τ_m t)⁻¹` as a convergent row sum, `∂_t C_m⁻¹ = ℓ_m⁻² J_{0,m}* J_{0,m}` with the summability of the
  contraction, and `∑_y |J_{m-1}(x, y)| ≤ C/b` with its summability, `J_{m-1}` at the mass `b⁻² t` of level `m - 1`.
* `m < M` is automatic on `ℤ⁴`: every level has a next one. -/
def GaussianReference.onZ4.Stmt : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
    ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ReferenceZ4Integrable b m ν t ∧
      -- the `ν`-derivatives read are true derivatives (the `t`-derivative is the `HasDerivWithinAt` clause)
      (∀ x : Site, DifferentiableAt ℝ (fun ν' => refInvZ4 b m ν' t x) ν) ∧
      (∀ i ≤ m, ∀ x y : Site, DifferentiableAt ℝ (fun ν' => condMeanZ4 b i m ν' t x y) ν) ∧
      -- e.refform
      (∀ q ∈ momentumBox, (0 < t ∨ q ≠ 0) →
        c * (omegaSymbol q + t) ≤ (refSymbol b m ν t q)⁻¹ ∧ (refSymbol b m ν t q)⁻¹ ≤ C * (omegaSymbol q + t)) ∧
      -- e.refdecay
      (∀ x : Site,
        |refInvZ4 b m ν t x| + |deriv (fun ν' => refInvZ4 b m ν' t x) ν| +
          |derivWithin (fun t' => refInvZ4 b m ν t' x) (Set.Ici 0) t| ≤ C * Real.exp (-c * siteNorm x)) ∧
      -- e.profile
      (∀ i ≤ m, ∀ x y : Site,
        |condMeanZ4 b i m ν t x y| + |deriv (fun ν' => condMeanZ4 b i m ν' t x y) ν| +
          (b : ℝ) ^ (m - i) * ∑ k, |condMeanZ4 b i m ν t (x + unitVec k) y - condMeanZ4 b i m ν t x y| ≤
            C * ((b : ℝ) ^ (m - i))⁻¹ *
              Real.exp (-c * siteNorm (x - ((b ^ (m - i) : ℕ) : ℤ) • y) / (b : ℝ) ^ (m - i))) ∧
      -- e.refgamma
      (∀ x y : Site, |refGammaZ4 b m ν t x y| ≤ C * Real.exp (-c * siteNorm (x - y) / b)) ∧
      -- e.refcov
      (∀ x : Site, |refCovKernelZ4 b m ν t x| ≤ C / (1 + siteNorm x) ^ 2) ∧
      -- `J_{0,m} 1 = ℓ_m⁻¹ (1 + τ_m t)⁻¹`
      (∀ x : Site, HasSum (fun y => condMeanZ4 b 0 m ν t x y) (((b : ℝ) ^ m)⁻¹ * (1 + tau b m * t)⁻¹)) ∧
      -- `∂_t C_m⁻¹ = ℓ_m⁻² J_{0,m}* J_{0,m}`
      (∀ x y : Site, Summable (fun z => condMeanZ4 b 0 m ν t z x * condMeanZ4 b 0 m ν t z y) ∧
        HasDerivWithinAt (fun t' => refInvZ4 b m ν t' (x - y))
          ((((b : ℝ) ^ m) ^ 2)⁻¹ * ∑' z, condMeanZ4 b 0 m ν t z x * condMeanZ4 b 0 m ν t z y) (Set.Ici 0) t) ∧
      -- `∑_y |J_{m-1}(x,y)| ≤ C/b`
      (1 ≤ m → ∀ x : Site, Summable (fun y => |refJZ4 b (m - 1) ν (t / (b : ℝ) ^ 2) x y|) ∧
        ∑' y, |refJZ4 b (m - 1) ν (t / (b : ℝ) ^ 2) x y| ≤ C / b)

/-- **Proposition 7.2 on `ℤ⁴`** (paper line 790 with lines 730–744; line 1667: "with `ℤ⁴` again in place of the torus of side
`L/b`"; uses 2072 "the coefficients on `ℤ⁴` at mass zero converge along the levels", 3563, 3584–3630).

Paper: *Propositions 7.1 and 7.2 … hold there [on `ℤ⁴`, for `t ≥ 0`] with the same constants.*

Form of the Lean statement: that of `ConsecutiveLevels.Stmt`, read on `ℤ⁴`. The primed objects are the same kernels at level
`m - 1`, at the same `ν` and `t`. `e.levels` holds at every level `m ≥ 1` (`m < M` is automatic). The norm `e.norm4` of the
difference of the profiles is stated at every `x₁` with the summability of its sum (the profiles and the norm are
`tsum`s; the profiles on `ℤ⁴` are invariant under translations of level `m`, so the maximum over `x₁` is the value at any
`x₁`), together with the summability of the sums defining the two profiles. -/
def ConsecutiveLevels.onZ4.Stmt : Prop :=
  ∃ c > (0 : ℝ), ∃ ϱ'₀ > (0 : ℝ), ∀ ϱ' ∈ Set.Ioc (0 : ℝ) ϱ'₀, ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
    ∃ Cb > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      -- e.levels
      (∀ x y y' : Site,
        |refInvZ4 b m ν t (x - y) - refInvZ4 b (m - 1) ν t (x - y)| +
            |refGammaZ4 b m ν t x y - refGammaZ4 b (m - 1) ν t x y| +
            |refJZ4 b m ν t x y' - refJZ4 b (m - 1) ν t x y'| ≤
          Cb * ((b : ℝ) ^ m) ^ (-c) *
            (Real.exp (-c * siteNorm (x - y) / b) + Real.exp (-c * siteNorm (x - (b : ℤ) • y') / b))) ∧
      -- e.long, the long lines
      (∀ x : Site, |refCovKernelZ4 b m ν t x - refCovKernelZ4 b (m - 1) ν t x| ≤ Cb * ((b : ℝ) ^ m) ^ (-c)) ∧
      -- the profiles are summable
      (∀ ys : Fin 4 → Site, Summable (fun x => ∏ i, condMeanZ4 b 0 m ν t x (ys i)) ∧
        Summable (fun x => ∏ i, condMeanZ4 b 0 (m - 1) ν t x (ys i))) ∧
      -- e.long, the profiles in the norm e.norm4
      ∀ x₁ : Site,
        Summable (fun zs : Site × Site × Site =>
          Real.exp (ϱ' * (siteNorm (x₁ - zs.1) + siteNorm (x₁ - zs.2.1) + siteNorm (x₁ - zs.2.2)) / 4) *
            |quarticProfileZ4 b m ν t ![x₁, zs.1, zs.2.1, zs.2.2] -
              quarticProfileZ4 b (m - 1) ν t ![x₁, zs.1, zs.2.1, zs.2.2]|) ∧
        ∑' zs : Site × Site × Site,
            Real.exp (ϱ' * (siteNorm (x₁ - zs.1) + siteNorm (x₁ - zs.2.1) + siteNorm (x₁ - zs.2.2)) / 4) *
              |quarticProfileZ4 b m ν t ![x₁, zs.1, zs.2.1, zs.2.2] -
                quarticProfileZ4 b (m - 1) ν t ![x₁, zs.1, zs.2.1, zs.2.2]| ≤
          Cb * ((b : ℝ) ^ m) ^ (-c)

end Phi44
