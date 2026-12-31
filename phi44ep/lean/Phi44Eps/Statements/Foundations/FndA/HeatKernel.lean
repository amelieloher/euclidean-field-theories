module

public import Phi44Eps.Statements.S5.KernelStatements
public import Phi44Eps.Statements.Foundations.P1a.Kernels

/-!
# Background: the heat kernel of `ℤ³` through the walk on `ℤ` (survey rows K1–K3)

The bounds and identities that the paper uses are statements of Section 5 (`HeatKernelBasic`, `HeatKernelBounds`, `KineticKernelBounds`, `KernelRowSums`, `InteractionIncreases`) and of P1a (`HeatKernelEquation`,
`KineticSubordination`, `CutKernelMass`, `TorusKernelPeriodisation`, `GreenKernelInverse`). This file contains the statements between them and Mathlib. All constants are chosen before `ε`, `t` and the site.

* `lineHeatKernel t n`, the heat kernel of `ℤ`; `HeatKernelProduct`: `p_t(x)` is the product of three of them.
* `LineHeatKernel.partBasic`, `partBounds`, `partShape`.
* `GreenSubordination`, `KineticResolvent`: `A⁻¹` as an integral over heat times, and `-A` as an integral of resolvents.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44Eps

/-- The heat kernel `(2π)⁻¹ ∫_{-π}^{π} e^{-2t(1-cos θ)} cos(nθ) dθ` of `ℤ`, for the generator `(Δf)(n) = f(n+1) + f(n-1) - 2f(n)`. -/
noncomputable def lineHeatKernel (t : ℝ) (n : ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.cos (n * θ)

/-- **The heat kernel of `ℤ³` is a product** (K1, line 171), for all real `t`. Route: `cos(p·x)` is the real part of a product of exponentials; Fubini on `[-π,π]³`, and the odd parts vanish. Size 120. -/
def HeatKernelProduct.Stmt : Prop := ∀ (t : ℝ) (x : Site), heatKernel t x = ∏ k, lineHeatKernel t (x k)

/-- **The heat kernel of `ℤ`, elementary properties** (K1). For `t ≥ 0` it is a probability on `ℤ`, even, a semigroup, positive for `t > 0`, and the solution of the heat equation. With
`HeatKernelProduct` it gives `HeatKernelBasic` and `HeatKernelEquation`.
Route: `lineHeatKernel t n = e^{-2t} ∑_{k-l=n} t^{k+l}/(k! l!)`, from the expansion of `e^{te^{iθ}} e^{te^{-iθ}}`; all claims but the semigroup are visible there, and the semigroup is the product of Fourier series. Size 300. -/
def LineHeatKernel.partBasic.Stmt : Prop :=
  (∀ t : ℝ, 0 ≤ t → (∀ n, 0 ≤ lineHeatKernel t n) ∧ HasSum (lineHeatKernel t) 1 ∧ (0 < t → ∀ n, 0 < lineHeatKernel t n)) ∧
  (∀ (t : ℝ) (n : ℤ), lineHeatKernel t (-n) = lineHeatKernel t n ∧ lineHeatKernel 0 n = (if n = 0 then 1 else 0) ∧
    HasDerivAt (fun s => lineHeatKernel s n) (lineHeatKernel t (n + 1) + lineHeatKernel t (n - 1) - 2 * lineHeatKernel t n) t ∧
    HasSum (fun p : {p : ℕ × ℕ // (p.1 : ℤ) - p.2 = n} => Real.exp (-(2 * t)) * (t ^ (p.1.1 + p.1.2) / (p.1.1.factorial * p.1.2.factorial))) (lineHeatKernel t n)) ∧
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ n, HasSum (fun m => lineHeatKernel s m * lineHeatKernel t (n - m)) (lineHeatKernel (s + t) n)

/-- The difference `(∇f)(n) = f(n+1) - f(n)` on `ℤ`. -/
def lineDiff (f : ℤ → ℝ) (n : ℤ) : ℝ := f (n + 1) - f n

/-- **The heat kernel of `ℤ`, bounds** (K1; e.ferro.heat, line 970, and line 974). The upper bound with `k` differences and any exponential rate `a/√t`, for `t ≥ 1`; the lower bound for `|n| ≤ a√t`; and the bound
`t^{|n|}/|n|!` for all times (the bound of line 974 on `ℤ³` follows with `∏ t^{|x_k|}/|x_k|! ≤ (3t)^{|x|₁}/|x|₁!`). With `HeatKernelProduct` it gives `HeatKernelBounds`.
Route: upper bound: move the contour of `∫ e^{-2t(1-cos θ)} (e^{iθ}-1)^k e^{inθ} dθ` to `θ + ib`, `b = ±a/√t` (periodicity; the integrand is entire), where
`Re(1 - cos(θ+ib)) = 1 - cos θ cosh b ≥ 2θ²/π² - (cosh b - 1)`, and `t(cosh(a/√t) - 1)` is bounded for `t ≥ 1`. Lower bound: `√t · p_t(n)` converges to the Gaussian density uniformly in `n`
(dominated convergence in the integral) and `partShape` or compactness for bounded `t`. Port: BAL `Green/Lattice/HeatKernelBounds`. Size 500. -/
def LineHeatKernel.partBounds.Stmt : Prop :=
  (∀ (k : ℕ) (a : ℝ), 0 < a → ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ n : ℤ,
    |(lineDiff^[k] (lineHeatKernel t)) n| ≤ C * t ^ (-((1 + k : ℝ) / 2)) * Real.exp (-(a * |(n : ℝ)| / √t))) ∧
  (∀ a : ℝ, 0 < a → ∃ c > (0 : ℝ), ∀ t : ℝ, 1 ≤ t → ∀ n : ℤ, |(n : ℝ)| ≤ a * √t → c * t ^ (-(1 / 2 : ℝ)) ≤ lineHeatKernel t n) ∧
  ∀ t : ℝ, 0 ≤ t → ∀ n : ℤ, lineHeatKernel t n ≤ t ^ n.natAbs / n.natAbs.factorial

/-- **The heat kernel of `ℤ` is log-concave** (K1; for the reflections of Section 6, lines 1525–1527, and for monotonicity in the distance). For `t ≥ 0` the product `p_t(m)p_t(n)` does not increase when `m` and `n` are moved apart
with the same sum. In particular `p_t` is nonincreasing in `|n|`. With `HeatKernelProduct`: `p_t(x - x') ≥ p_t(x - θx')` for `x`, `x'` on the same side of a reflection plane, for the planes orthogonal to a coordinate
direction and for the diagonal planes; this is the hypothesis on the kernel in Section 6 (`KernelReflection`).
Route: `p_t(m)p_t(n)` is the kernel at `(m,n)` of the walk on `ℤ²`; in the coordinates `u = m+n`, `v = m-n` it is `∑_j` (Poisson weight of `j` steps) × `2^{-2j} b_j(u) b_j(v)` with the symmetric binomial weights `b_j`,
since a step of the walk changes `u` and `v` independently by `±1`; and `b_j(v)` does not increase in `|v|` on numbers of one parity. Alternative: a limit of convolutions of log-concave sequences. Size 350. -/
def LineHeatKernel.partShape.Stmt : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (∀ m n m' n' : ℤ, m + n = m' + n' → |m - n| ≤ |m' - n'| → lineHeatKernel t m' * lineHeatKernel t n' ≤ lineHeatKernel t m * lineHeatKernel t n) ∧
    ∀ n n' : ℤ, |n| ≤ |n'| → lineHeatKernel t n' ≤ lineHeatKernel t n

/-- **The Green function as an integral over heat times** (K2; used for (e.ferro.kernels), line 972, and in Section 8). `A⁻¹(x) = Γ(α/2)⁻¹ ∫₀^∞ t^{α/2-1} p_t(x) dt`, for `0 ≤ ε < 1`; the integral
converges, since `p_t(x) ≤ C t^{-3/2}`.
With `LineHeatKernel.partBounds` this and the subordination of `A` (`KernelRowSums`, `KineticSubordination`) give `KineticKernelBounds`, with constants that do not depend on `ε ∈ [0,1/5]`: split the integrals at `t = |x|²`.
Route: `s^{-α/2} = Γ(α/2)⁻¹ ∫ t^{α/2-1}e^{-ts}dt` and Fubini over the Brillouin zone, where `ω⁻¹` is integrable (`GreenKernelInverse`). Size 150. -/
def GreenSubordination.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ x : Site,
    IntegrableOn (fun t : ℝ => t ^ (alphaExp ε / 2 - 1) * heatKernel t x) (Set.Ioi 0) ∧
    greenKernel ε x = (Real.Gamma (alphaExp ε / 2))⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (alphaExp ε / 2 - 1) * heatKernel t x

/-- **`-A` as an integral of resolvents** (K3; lines 1066–1080, reflection positivity). For `x ≠ 0`, `-A(x) = (sin(πα/2)/π) ∫₀^∞ s^{α/2} (-Δ+s)⁻¹(x) ds`, and the integral converges. The factor is positive, since
`0 < α/2 < 1`. The kernel of `(-Δ+s)⁻¹` is `laplaceKernel (fun u => (u+s)⁻¹)`.
Route: `(-Δ+s)⁻¹ = ∫ e^{-ts} e^{tΔ} dt`, Tonelli, `∫ s^{α/2}e^{-ts}ds = Γ(1+α/2)t^{-1-α/2}`, the subordination of `A` off the diagonal, and `c_α/Γ(1+α/2) = sin(πα/2)/π`. Size 180. -/
def KineticResolvent.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ x : Site, x ≠ 0 →
    (∀ s : ℝ, 0 < s → 0 ≤ laplaceKernel (fun u => (u + s)⁻¹) x) ∧
    IntegrableOn (fun s : ℝ => s ^ (alphaExp ε / 2) * laplaceKernel (fun u => (u + s)⁻¹) x) (Set.Ioi 0) ∧
    -kineticKernel ε x = Real.sin (Real.pi * (alphaExp ε / 2)) / Real.pi *
      ∫ s in Set.Ioi (0 : ℝ), s ^ (alphaExp ε / 2) * laplaceKernel (fun u => (u + s)⁻¹) x

end Phi44Eps
