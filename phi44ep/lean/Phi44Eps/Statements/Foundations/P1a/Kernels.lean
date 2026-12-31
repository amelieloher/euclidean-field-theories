module

public import Phi44Eps.Defs.P1a.Scaling
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Background: the kernels are those of the paper

The definitions of `Core/Kernels.lean` are Fourier integrals and time integrals. These statements say that they are the objects of the paper: lines 170–201, 761, 3862–3870, 5453.
-/

@[expose] public section

open MeasureTheory
open scoped FourierTransform

namespace Phi44Eps

/-- `p_t(x)` is the kernel of `e^{tΔ}` (line 171): `p₀ = δ₀`, `∂_t p_t = Δp_t`; it is nonnegative with total mass one for `t ≥ 0`. -/
def HeatKernelEquation.Stmt : Prop :=
  (∀ x : Site, heatKernel 0 x = if x = 0 then 1 else 0) ∧
  (∀ (t : ℝ) (x : Site), HasDerivAt (fun s => heatKernel s x)
    (∑ k : Fin 3, (heatKernel t (x + Pi.single k 1) + heatKernel t (x - Pi.single k 1) - 2 * heatKernel t x)) t) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x : Site, 0 ≤ heatKernel t x) ∧
  ∀ t : ℝ, 0 ≤ t → HasSum (heatKernel t) 1

/-- (e.subordination, line 173): `A = c_α ∫₀^∞ (1 - e^{tΔ}) t^{-1-α/2} dt`, for `0 ≤ ε < 1`. -/
def KineticSubordination.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ x : Site,
    IntegrableOn (fun t => ((if x = 0 then 1 else 0) - heatKernel t x) * t ^ (-1 - alphaExp ε / 2)) (Set.Ioi 0) ∧
    kineticKernel ε x = subordConst ε * ∫ t in Set.Ioi 0, ((if x = 0 then 1 else 0) - heatKernel t x) * t ^ (-1 - alphaExp ε / 2)

/-- (e.DR, line 179) and line 201: for `R > 0` the integral of `D_R` converges, `d_R = ∑ₓ D_R(x)`, and `-R ∂_R D_R = α d_R K_R`. -/
def CutKernelMass.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ R : ℝ, 0 < R →
    (∀ x : Site, IntegrableOn (fun t => heatKernel t x * t ^ (-1 - alphaExp ε / 2)) (Set.Ioi (R ^ 2))) ∧
    HasSum (cutKernel ε R) (cutMass ε R) ∧
    ∀ x : Site, HasDerivAt (fun r => cutKernel ε r x) (-(alphaExp ε * cutMass ε R * smoothingKernel R x) / R) R

/-- `A⁻¹(x)` is the Green function of `A` (line 150): `1/ω` is integrable, and `A A⁻¹ = 1` with an absolutely convergent sum. -/
def GreenKernelInverse.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
    IntegrableOn (fun p => (latticeSymbol ε p)⁻¹) brillouinZone ∧
    ∀ x : Site, HasSum (fun y => kineticKernel ε (x - y) * greenKernel ε y) (if x = 0 then 1 else 0)

/-- On every torus the kernels of `e^{tΔ}`, `A` and `D_R`, functions of the Laplacian of the torus, are the sums over the periodic images of those on `ℤ³`, with the images of the
origin (lines 761, 5453), and the row sums of `D_R` are `d_R`. -/
def TorusKernelPeriodisation.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (x : TorusSite N),
    (∀ t : ℝ, 0 ≤ t → HasSum (fun z : Site => heatKernel t (torusRep x + (N : ℤ) • z)) (torusHeatKernel N t x)) ∧
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      HasSum (fun z : Site => kineticKernel ε (torusRep x + (N : ℤ) • z)) (torusKineticKernel N ε x) ∧
      ∀ R : ℝ, 0 < R →
        HasSum (fun z : Site => cutKernel ε R (torusRep x + (N : ℤ) • z)) (torusCutKernel N ε R x) ∧
        ∑ y : TorusSite N, torusCutKernel N ε R y = cutMass ε R

/-- `𝒢` is the kernel of `(-Δ)^{-α/2}` on `ℝ³` (e.scal.riesz, line 3867), the operator with the symbol `|p|^{-α}`: for `f, q ∈ C_c(ℝ³)`,
`∬ f(x)𝒢(x-y)q(y) dx dy = ∫ |p|^{-α} f̂(p) conj(q̂(p)) dp/(2π)³`, here with Mathlib's Fourier transform, `p = 2πξ`. -/
def RieszKernelFourier.Stmt : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ f q : Space → ℝ, IsCc f → IsCc q →
    Integrable (fun z : Space × Space => f z.1 * rieszKernel ε (z.1 - z.2) * q z.2) ∧
    Integrable (fun ξ : Space => (2 * Real.pi * ‖ξ‖) ^ (-alphaExp ε) *
      (𝓕 (fun x => (f x : ℂ)) ξ * starRingEnd ℂ (𝓕 (fun x => (q x : ℂ)) ξ)).re) ∧
    rieszForm ε f q = ∫ ξ : Space, (2 * Real.pi * ‖ξ‖) ^ (-alphaExp ε) *
      (𝓕 (fun x => (f x : ℂ)) ξ * starRingEnd ℂ (𝓕 (fun x => (q x : ℂ)) ξ)).re

end Phi44Eps
