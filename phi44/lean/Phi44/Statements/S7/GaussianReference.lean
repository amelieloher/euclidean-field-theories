module

public import Phi44.Defs.S7.Reference
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Proposition 7.1 (`p.reference`, paper line 615): the Gaussian reference
-/

@[expose] public section

open scoped Matrix

namespace Phi44

/-- **Proposition 7.1** (`p.reference`, paper lines 615–636, proof 580–658).

Paper: *There are absolute constants `c, C > 0` such that, for `ν ∈ [1/2, 2]`, `t ∈ (0, 1]`, `0 ≤ i ≤ m ≤ M` and all sites
`x, y`, (e.refform) `c(-Δ + t) ≤ C_m⁻¹(ν, t) ≤ C(-Δ + t)`; (e.refdecay)
`|C_m⁻¹(x,y)| + |∂_ν C_m⁻¹(x,y)| + |∂_t C_m⁻¹(x,y)| ≤ C e^{-c|x-y|}`; (e.profile)
`|J_{i,m}(x,y)| + |∂_ν J_{i,m}(x,y)| + b^{m-i}|∇_x J_{i,m}(x,y)| ≤ C b^{i-m} e^{-c|x - b^{m-i}y|/b^{m-i}}`. If `m < M`, then
(e.refgamma) `|Γ_m(x,y)| ≤ C e^{-c|x-y|/b}`. If `t (L/ℓ_m)² ≥ 1`, then (e.refcov) `|C_m(x,y)| ≤ C (1 + |x-y|)^{-2}`. Further,
`J_{0,m}` maps the constant `1` to the constant `ℓ_m⁻¹(1 + τ_m t)⁻¹`, `∂_t C_m⁻¹ = ℓ_m⁻² J_{0,m}* J_{0,m}`, and
`∑_y |J_{m-1}(x,y)| ≤ C/b` if `m ≥ 1`.*

Form of the Lean statement.
* Tori: the level `m` is given by its side `N`, even (module docstring of `Defs/Torus`); `m < M` means that the side is
  `b N'` with `N'` even (the side at level `m + 1`), the second conjunct. `b ≥ 3` is odd (line 588); `c, C` come before `b`
  (absolute).
* `∂_ν`, `∂_t`: `deriv` of the entries; `Background/ReferenceSmooth` states that the entries are smooth for `ν, t > 0`, so the
  `deriv` are the true derivatives. `∂_t C_m⁻¹ = ℓ_m⁻² J_{0,m}* J_{0,m}` is stated with `HasDerivAt`.
* `|∇_x J_{i,m}(x,y)|`: the sum over `k` of `|J_{i,m}(x + e_k, y) - J_{i,m}(x, y)|`, which lies between the Euclidean norm of
  the gradient and twice it; the constant `C` absorbs the factor.
* `J_{m-1}` is `refJ` at level `m - 1` (side `b N`) at the mass `b⁻² t` of that level in the chain whose mass at level `m` is
  `t` (line 608).
* `t (L/ℓ_m)² ≥ 1` is `1 ≤ t N²`.
* (A `deriv` and a matrix inverse are the paper's objects only where the limit exists and the matrix is
  invertible): the statement concludes that `C_m` is positive definite and that the entries of `C_m⁻¹` and of `J_{i,m}` are
  differentiable in `ν` (the `t`-derivative of `C_m⁻¹` is given by the `HasDerivAt` clause). These also follow from the
  background statements `ReferenceMatrices.posDef.Stmt` and `ReferenceMatrices.contDiff.Stmt`. -/
def GaussianReference.Stmt : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
    (∀ (N : ℕ) [NeZero N], Even N → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      -- the objects read are the paper's
      (refCov b m N ν t).PosDef ∧
      (∀ x y : TorusSite N, DifferentiableAt ℝ (fun ν' => (refCov b m N ν' t)⁻¹ x y) ν) ∧
      (∀ i ≤ m, ∀ (x : TorusSite (b ^ (m - i) * N)) (y : TorusSite N),
        DifferentiableAt ℝ (fun ν' => condMean b i m N ν' t x y) ν) ∧
      -- e.refform
      FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ))) (refCov b m N ν t)⁻¹ ∧
      FormLE (refCov b m N ν t)⁻¹ (C • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ))) ∧
      -- e.refdecay
      (∀ x y : TorusSite N,
        |(refCov b m N ν t)⁻¹ x y| + |deriv (fun ν' => (refCov b m N ν' t)⁻¹ x y) ν| +
          |deriv (fun t' => (refCov b m N ν t')⁻¹ x y) t| ≤ C * Real.exp (-c * torusDist x y)) ∧
      -- e.profile
      (∀ i ≤ m, ∀ (x : TorusSite (b ^ (m - i) * N)) (y : TorusSite N),
        |condMean b i m N ν t x y| + |deriv (fun ν' => condMean b i m N ν' t x y) ν| +
          (b : ℝ) ^ (m - i) * ∑ k, |condMean b i m N ν t (x + unitSite k) y - condMean b i m N ν t x y| ≤
            C * ((b : ℝ) ^ (m - i))⁻¹ *
              Real.exp (-c * torusDist x (scaleSite (b ^ (m - i)) y) / (b : ℝ) ^ (m - i))) ∧
      -- e.refcov
      (1 ≤ t * (N : ℝ) ^ 2 → ∀ x y : TorusSite N, |refCov b m N ν t x y| ≤ C / (1 + torusDist x y) ^ 2) ∧
      -- `J_{0,m} 1 = ℓ_m⁻¹ (1 + τ_m t)⁻¹`
      (condMean b 0 m N ν t *ᵥ fun _ => 1) = (fun _ => ((b : ℝ) ^ m)⁻¹ * (1 + tau b m * t)⁻¹) ∧
      -- `∂_t C_m⁻¹ = ℓ_m⁻² J_{0,m}* J_{0,m}`
      (∀ x y : TorusSite N, HasDerivAt (fun t' => (refCov b m N ν t')⁻¹ x y)
        ((((b : ℝ) ^ m) ^ 2)⁻¹ * ((condMean b 0 m N ν t)ᵀ * condMean b 0 m N ν t) x y) t) ∧
      -- `∑_y |J_{m-1}(x,y)| ≤ C/b`
      (1 ≤ m → ∀ x : TorusSite (b * N), ∑ y, |refJ b (m - 1) N ν (t / (b : ℝ) ^ 2) x y| ≤ C / b)) ∧
    -- e.refgamma, `m < M`
    ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∀ x y : TorusSite (b * N'), |refGamma b m N' ν t x y| ≤ C * Real.exp (-c * torusDist x y / b)

end Phi44
