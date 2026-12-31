module

public import Phi44Eps.Statements.Foundations.FndA.HeatKernel
public import Phi44Eps.Defs.P1a.Scaling

/-!
# Background: the local limit theorem and the Riesz kernel (survey rows K4, K5)

Paper `paper/phi44eps.tex`, lines 3274–3290, 3651–3655, 3859–3869. The local limit theorem on `ℤ³` in units of the length is `LatticeHeatKernelLimit.Stmt` (Section 10): `|R³K_R(x) - k(x/R)| ≤ CR⁻²e^{-c|x|/R}`
for `R ≥ 1`. It contains (e.scal.llt), since `R³k_R(x) = k(x/R)` and `e^{-cs} ≤ C(1+s)^{-5}`. The comparison of the Green functions is
`GreenKernelAsymptotics.Stmt` (Section 11). Here are the one-dimensional statement from which the first follows, and the formula for the Riesz kernel which the second needs.
-/

@[expose] public section

open MeasureTheory

namespace Phi44Eps

/-- **The local limit theorem for the walk on `ℤ`** (K4). For every rate `a` and `t ≥ 1`, `|p_t(n) - (4πt)^{-1/2} e^{-n²/(4t)}| ≤ C t^{-3/2} e^{-a|n|/√t}`.

With `HeatKernelProduct` and `LineHeatKernel.partBounds` the product of three factors gives the first bound of `LatticeHeatKernelLimit`, with any rate; the bound of the norms there follows with `MidpointRule`.
Route: `p_t(n)` and the Gaussian are the integrals of `e^{-2t(1-cos θ)+inθ}` over `[-π,π]` and of `e^{-tθ²+inθ}` over `ℝ`. Shift both contours by `±ia/√t`; the difference of the exponents is `O(t|θ+ib|⁴)` for `|θ| ≤ 1`, and the rest is
exponentially small in `t`. Shifting `[-π,π]` uses periodicity, the Gaussian integral is explicit. Size 350. -/
def LineHeatKernelLimit.Stmt : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ n : ℤ,
    |lineHeatKernel t n - (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-((n : ℝ) ^ 2 / (4 * t)))| ≤ C * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a * |(n : ℝ)| / √t))

/-- **The Riesz kernel as an integral over heat times** (K5; line 3864: "The operator `(-Δ)^{-α/2}` is `Γ(α/2)⁻¹∫₀^∞ t^{α/2-1}e^{tΔ}dt`, on the lattice and on `ℝ³`. On `ℝ³` it has the kernel" `𝒢`). For `x ≠ 0`,
`𝒢(x) = Γ(α/2)⁻¹ ∫₀^∞ t^{α/2-1}(4πt)^{-3/2}e^{-|x|²/(4t)}dt`.

With `GreenSubordination`, `LatticeHeatKernelLimit` (Section 10) and `HeatKernelBounds` (Section 5) it gives `GreenKernelAsymptotics` (Section 11): subtract the two integrals; for `t ≥ 1` the difference is at most
`C∫₁^∞ t^{α/2-1}t^{-5/2}e^{-c|x|/√t}dt ≤ C|x|^{α-5}`, and for `t ≤ 1` both kernels are at most `C_k|x|^{-k}` with `t`-integrable constants. That deduction has the size 200.
Route: the substitution `t = |x|²/(4s)` and the integral of the Gamma function. Size 80. -/
def RieszKernelHeat.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ x : Space, x ≠ 0 →
    IntegrableOn (fun t : ℝ => t ^ (alphaExp ε / 2 - 1) * ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖x‖ ^ 2 / (4 * t))))) (Set.Ioi 0) ∧
    rieszKernel ε x = (Real.Gamma (alphaExp ε / 2))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (alphaExp ε / 2 - 1) * ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖x‖ ^ 2 / (4 * t))))

end Phi44Eps
