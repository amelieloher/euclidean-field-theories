module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.StepObjectsZ4
public import Mathlib.Topology.ContinuousOn

/-!
# The reference on `ℤ⁴` in Section 8: Lemma 8.3 there, and its kernels and their derivatives

* `ReferenceTotals.onZ4.Stmt`: the sentence of Lemma 8.3 (`l.totals`) on `ℤ⁴` (line 1740).
* `ReferenceKernels.fourierSeries.Stmt` (background): the symbols of `C_m⁻¹` and `∂_t C_m⁻¹` on `ℤ⁴` (lines 1667, 1704–1706).
* `ReferenceKernels.massDerivative.Stmt` (background): `∂_t J_{0,m}` and `∂_t Γ_m` on `ℤ⁴` (line 2164).
* `ReferenceKernels.massDerivativePeriodized.Stmt` (background): `∂_t C_m⁻¹` of the torus is the periodisation of the kernel on
  `ℤ⁴`, which depends continuously on `(ν, t)` up to `t = 0` (lines 1669, 2164, 2932–2934).

All objects are those of `S7/Defs/ReferenceZ4` and `StepObjectsZ4`. Every derivative and sum that is read is asserted to
exist.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace Phi44

/-- **Lemma 8.3, the sentence on `ℤ⁴`** (`l.totals`, paper line 1740, proof 1681–1694; used at 2072–2074 "On `ℤ⁴` at mass zero
`\overline{P_{k+1}} = 1` and `𝗌(∂_νC_{k+1}⁻¹) = -2` by Lemma 8.3", 2084–2096).

Paper: *On `ℤ⁴` the same holds with `e^{-cL/ℓ_m}` replaced by zero, also at `t = 0`*, where "the same" is: *The totals of `C_m⁻¹`,
`∂_t C_m⁻¹`, `∂_ν C_m⁻¹` and `P_m` are `t d_m`, `d_m²`, `0` and `d_m⁴`. For all sites `x` and `y`, `|∂_ν C_m(x,y)| ≤ C`,
`|𝗌(∂_ν C_m⁻¹) + 2d_m²| ≤ C(t² + e^{-cL/ℓ_m})`, `|𝗌(∂_t C_m⁻¹)| + |∂_ν 𝗌(∂_t C_m⁻¹)| ≤ C`.*

Lean form.
* `t ∈ [0, 1]` in place of `t ∈ [0, θ]` (as in `ReferenceTotals.partRef.Stmt`), no infrared condition (`L = ∞`); `C` absolute.
* A total is a convergent sum (`HasSum`) of the kernel `x ↦ F(0, x)`; the total of `P_m` is the sum over `y₂, y₃, y₄` of
  `P_m^∞(0, y₂, y₃, y₄)`, the sums over `x` that define `P_m^∞` being summable.
* `∂_t` is the derivative within `[0, ∞)`, `∂_ν` the derivative; both are asserted to exist where they are read.
* The second moments are absolutely convergent sums, asserted. At `t = 0` the bound is the equality `𝗌(∂_ν C_m⁻¹) = -2`. -/
def ReferenceTotals.onZ4.Stmt : Prop :=
  ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
    ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ReferenceZ4Integrable b m ν t ∧
      (∀ x : Site, DifferentiableWithinAt ℝ (fun t' => refInvZ4 b m ν t' x) (Set.Ici 0) t ∧
        DifferentiableAt ℝ (fun ν' => refInvZ4 b m ν' t x) ν) ∧
      -- the totals
      HasSum (refInvZ4 b m ν t) (t * (1 + t * tau b m)⁻¹) ∧
      HasSum (refInvDerivTZ4 b m ν t) (((1 + t * tau b m)⁻¹) ^ 2) ∧
      HasSum (refInvDerivNuZ4 b m ν t) 0 ∧
      (∀ ys : Fin 4 → Site, Summable fun x => ∏ i, condMeanZ4 b 0 m ν t x (ys i)) ∧
      HasSum (fun ys : Fin 3 → Site => quarticProfileZ4 b m ν t (Fin.cons 0 ys)) (((1 + t * tau b m)⁻¹) ^ 4) ∧
      -- `|∂_ν C_m| ≤ C`
      (∀ x : Site, DifferentiableAt ℝ (fun ν' => refCovKernelZ4 b m ν' t x) ν ∧
        |deriv (fun ν' => refCovKernelZ4 b m ν' t x) ν| ≤ C) ∧
      -- the second moments
      Summable (fun y : Site => (y 0 : ℝ) ^ 2 * refInvDerivNuZ4 b m ν t y) ∧
      |secondMomentZ4 (refInvDerivNuZ4 b m ν t) + 2 * ((1 + t * tau b m)⁻¹) ^ 2| ≤ C * t ^ 2 ∧
      Summable (fun y : Site => (y 0 : ℝ) ^ 2 * refInvDerivTZ4 b m ν t y) ∧
      DifferentiableAt ℝ (fun ν' => secondMomentZ4 (refInvDerivTZ4 b m ν' t)) ν ∧
      |secondMomentZ4 (refInvDerivTZ4 b m ν t)| +
        |deriv (fun ν' => secondMomentZ4 (refInvDerivTZ4 b m ν' t)) ν| ≤ C

/-- **Background** (paper lines 1667, 1704–1706; used at 1694–1697, 2072–2074, 2088–2092). Not a numbered statement.

The kernels of `C_m⁻¹` and `∂_t C_m⁻¹` on `ℤ⁴` have the symbols `1/Ĉ_m = A_0/𝒟` and `∑_k ĵ(q + 2πk)²`: line 1667, "where (e.alias)
holds for all `q ∈ [-π, π]⁴`", and line 1706, "`ℓ_m² ∑_k ĵ(q + 2πk)²` is the symbol of `J_{0,m}*J_{0,m}`", with
`∂_t C_m⁻¹ = ℓ_m⁻² J_{0,m}*J_{0,m}`. Line 2074 reads the second moment of `∂_t C_{k+1}⁻¹` at mass zero from this symbol. The
symbol
of a convolution is the sum of its Fourier series; the kernels are even, so this is a cosine series. Both symbols are read
through `𝒟` (`refSymbolD`), so the statement includes `q = 0`, `t = 0`. -/
def ReferenceKernels.fourierSeries.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ReferenceZ4Integrable b m ν t ∧
    (∀ x : Site, DifferentiableWithinAt ℝ (fun t' => refInvZ4 b m ν t' x) (Set.Ici 0) t) ∧
    ∀ q ∈ momentumBox,
      HasSum (fun x : Site => refInvZ4 b m ν t x * Real.cos (∑ j, q j * (x j : ℝ)))
        (aliasA (b ^ m) ν t q 0 / refSymbolD b m ν t q) ∧
      HasSum (fun x : Site => refInvDerivTZ4 b m ν t x * Real.cos (∑ j, q j * (x j : ℝ)))
        (∑ k : Fin 4 → Fin (b ^ m), jhatSymbol b m ν t q k ^ 2)

/-- **Background** (paper line 2164, Step 4 of the proof of Proposition 8.12). Not a numbered statement.

Paper: *On `ℤ⁴`, `|∂_t J_{0,m}(x, y)| ≤ Cℓ_m⁻¹` by Lemma 8.2, and `∂_t Γ_m = -Γ_m (∂_t C_m⁻¹) Γ_m` is bounded.*

Lean form: for `t ∈ [0, 1]`, with the derivative within `[0, ∞)`. The first constant is absolute: `J_{0,m}(x, y)` is
`ℓ_m⁻¹(2π)⁻⁴ ∫ ∑_k ĵ(q + 2πk) cos(p_k·(x - ℓ_m y)) dq` (line 1706) and `∑_k |∂_t ĵ(q + 2πk)| ≤ C` (`ReferenceSymbols.Stmt`). The
second depends on `b` (the sums over the two inner sites, with the decay `e^{-c|x-y|/b}` of `Γ_m`), as Section 8 allows. -/
def ReferenceKernels.massDerivative.Stmt : Prop :=
  ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∃ Cb > (0 : ℝ),
    ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ReferenceZ4Integrable b m ν t ∧
      (∀ x y : Site, ∃ D : ℝ, HasDerivWithinAt (fun t' => condMeanZ4 b 0 m ν t' x y) D (Set.Ici 0) t ∧
        |D| ≤ C * ((b : ℝ) ^ m)⁻¹) ∧
      ∀ x y : Site, ∃ D : ℝ, HasDerivWithinAt (fun t' => refGammaZ4 b m ν t' x y) D (Set.Ici 0) t ∧ |D| ≤ Cb ∧
        HasSum (fun uv : Site × Site =>
          -(refGammaZ4 b m ν t x uv.1 * refInvDerivTZ4 b m ν t (uv.1 - uv.2) * refGammaZ4 b m ν t uv.2 y)) D

/-- **Background** (paper line 1669: "A convolution on a torus whose symbol is the restriction of a symbol on `ℤ⁴` has as kernel
the periodisation of the kernel on `ℤ⁴`", for `∂_t C_m⁻¹`; lines 2932–2934: "Let `ν^{(M)} → ν` … the symbols of `C^{(M)}`,
`(C^{(M)})⁻¹` and `∂_t C_m⁻¹(ν^{(M)}, t_m)` converge … Hence the entries of the three matrices converge, those of the last
two with
exponential decay uniform in `M`"). Not a numbered statement.

`ReferenceZ4.limit.Stmt` states the periodisation of `C_m` and `C_m⁻¹` and the limits `t → 0+` at a fixed `ν`. This
statement adds:
* for `t ∈ (0, 1]` and every even side `N`, `∂_t C_m⁻¹` of the torus is the periodisation of the kernel on `ℤ⁴`;
* the kernels of `C_m`, `C_m⁻¹` and `∂_t C_m⁻¹` on `ℤ⁴` are continuous in `(ν, t)` on `[1/2, 2] × [0, 1]`, which is what the
  sequence
  `(ν^{(M)}, t_m) → (ν, 0)` needs.
The uniform exponential decay is `e.refdecay` on `ℤ⁴` (`GaussianReference.onZ4.Stmt`). -/
def ReferenceKernels.massDerivativePeriodized.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ m : ℕ,
    (∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1, ReferenceZ4Integrable b m ν t ∧
      ∀ x : Site, DifferentiableWithinAt ℝ (fun t' => refInvZ4 b m ν t' x) (Set.Ici 0) t) ∧
    (∀ (N : ℕ) [NeZero N], Even N → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x y : TorusSite N,
      DifferentiableAt ℝ (fun t' => (refCov b m N ν t')⁻¹ x y) t ∧
      HasSum (fun v : Site => refInvDerivTZ4 b m ν t (torusLift x - torusLift y + (N : ℤ) • v))
        (refInvDerivT b m N ν t x y)) ∧
    ∀ x : Site,
      ContinuousOn (fun p : ℝ × ℝ => refCovKernelZ4 b m p.1 p.2 x) (Set.Icc (1 / 2) 2 ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => refInvZ4 b m p.1 p.2 x) (Set.Icc (1 / 2) 2 ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => refInvDerivTZ4 b m p.1 p.2 x) (Set.Icc (1 / 2) 2 ×ˢ Set.Icc 0 1)

end Phi44
