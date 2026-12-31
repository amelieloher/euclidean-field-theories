module

public import Phi44Eps.Defs.Lattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The kernels of the paper

Paper `paper/phi44eps.tex`, lines 142–248, 744–761, 5452–5458. Every operator of the paper is a function `F(-Δ)` of the Laplacian of `ℤ³` or of the torus
`(ℤ/Nℤ)³`; it is represented by its kernel `F(-Δ)(0,x)`, a function on `Site` or on `TorusSite N`, and the entry `(x,y)` of its matrix is the kernel at `x - y`.

* `laplaceKernel F x = (2π)⁻³ ∫_{[-π,π]³} F(ω₀(p)) cos(p·x) dp` with the symbol `ω₀ = lapSymbol` of `-Δ`: the kernel of `F(-Δ)` on `ℤ³`. The imaginary part of
  `e^{ip·x}` vanishes because `ω₀` is even.
* `torusLaplaceKernel N F x = N⁻³ ∑_{k ∈ (ℤ/N)³} F(ω₀(2πk/N)) cos(2πk·x/N)`: the kernel of `F(-Δ)` on the torus, a finite sum. For `heatKernel`,
  `kineticKernel`, `cutKernel` and `smoothingKernel` it is the sum over the periodic images of the kernel on `ℤ³`, with the images of the origin (lines 761, 5453): background
  `Phi44Eps.TorusKernelPeriodisation.Stmt`. This is false for `greenKernel`, whose images are not summable; `torusGreenKernel` is the inverse on functions of mean zero.
* `heatKernel`, `kineticKernel` (`A`), `greenKernel` (`A⁻¹`), `cutKernel` (`D_R`), `smoothingKernel` (`K_R`), and the same with the prefix `torus`.
* All integrands over the Brillouin zone are bounded, except that of `greenKernel` (integrable since `α < 3`). The time integral of `cutKernel` converges absolutely
  for `0 < R`, `0 < α`; for `R ≤ 0` it is a junk value. The statements have `0 < R` and `0 ≤ ε < 1` (at `ε = 1` the Gamma factor in `c_α` is `0` in Lean).
* `Space` is the Euclidean space `ℝ³`: its norm is the paper's `|·|` and its `volume` is Lebesgue measure. `siteNorm` is the Euclidean norm of a site (the paper's
  `|x|`), `siteSupNorm` the maximum norm `|x|_∞`, `torusNorm` the periodic distance to the origin.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace Phi44Eps

/-! ### Norms, momenta, representatives -/

/-- The Euclidean space `ℝ³`, for momenta, rescaled points and test functions. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A site as a point of `ℝ³`. -/
def siteToSpace (x : Site) : Space := WithLp.toLp 2 fun k => (x k : ℝ)

/-- The rescaled point `x/R` of `ℝ³` (lines 228, 230, 284–287). -/
def scaledSite (R : ℝ) (x : Site) : Space := R⁻¹ • siteToSpace x

/-- The Euclidean norm `|x|` of a site. -/
def siteNorm (x : Site) : ℝ := ‖siteToSpace x‖

/-- The maximum norm `|x|_∞` of a site (Mathlib's norm of `Fin 3 → ℤ`). -/
def siteSupNorm (x : Site) : ℝ := ‖x‖

/-- The box `[-n, n]³ ∩ ℤ³` (the paper's `𝒬_n`, line 355). -/
def box (n : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- The projection of `ℤ³` to the torus of side `N`. -/
def torusProj (N : ℕ) (x : Site) : TorusSite N := fun k => (x k : ZMod N)

/-- For `N > 0`, the representative of a site of the torus in the cube `[-N/2, N/2)³` (lines 761, 5457). Mathlib's `valMinAbs` is the representative in
`(-N/2, N/2]`, hence the two signs. -/
def torusRep {N : ℕ} (x : TorusSite N) : Site := fun k => -(-(x k)).valMinAbs

/-- For `N > 0`, the periodic distance `|x|` of a site of the torus to the origin; the periodic distance of `x` and `y` is `torusNorm (x - y)`. The nearest image is
found in each coordinate separately, so it is the Euclidean norm of `torusRep x`. -/
def torusNorm {N : ℕ} (x : TorusSite N) : ℝ := siteNorm (torusRep x)

/-- For `N > 0`, a function on `ℤ³` as a function on the torus through its values on the cube `[-N/2, N/2)³` (line 5457). -/
def restrictToTorus (N : ℕ) (h : Field) : TorusField N := fun x => h (torusRep x)

/-- `p·x = ∑ₖ pₖ xₖ` for a momentum and a site. -/
def momentumDot (p : Space) (x : Site) : ℝ := ∑ k, p k * (x k : ℝ)

/-- The Brillouin zone `[-π, π]³` (lines 145–149). -/
def brillouinZone : Set Space := {p | ∀ k, p k ∈ Set.Icc (-Real.pi) Real.pi}

/-! ### Functions of the Laplacian -/

/-- The exponent `α = (3 + ε)/2` (line 145). -/
def alphaExp (ε : ℝ) : ℝ := (3 + ε) / 2

/-- The symbol `2 ∑ₖ (1 - cos pₖ)` of `-Δ` (lines 145–149). -/
def lapSymbol (p : Space) : ℝ := 2 * ∑ k, (1 - Real.cos (p k))

/-- The symbol `ω(p) = (2 ∑ₖ (1 - cos pₖ))^{α/2}` of `A` (e.symbol, lines 145–149). -/
def latticeSymbol (ε : ℝ) (p : Space) : ℝ := lapSymbol p ^ (alphaExp ε / 2)

/-- The kernel `F(-Δ)(0,x) = (2π)⁻³ ∫_{[-π,π]³} F(ω₀(p)) cos(p·x) dp` of a function of the Laplacian of `ℤ³`. -/
def laplaceKernel (F : ℝ → ℝ) (x : Site) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, F (lapSymbol p) * Real.cos (momentumDot p x)

/-- For `N > 0`, the momentum `2πk/N` of the torus of side `N`. -/
def torusMomentum {N : ℕ} (k : TorusSite N) : Space := WithLp.toLp 2 fun i => 2 * Real.pi * ((k i).val : ℝ) / N

/-- For `N > 0`, the kernel `F(-Δ)(0,x) = N⁻³ ∑ₖ F(ω₀(2πk/N)) cos(2πk·x/N)` of a function of the Laplacian of the torus of side `N`. -/
def torusLaplaceKernel (N : ℕ) [NeZero N] (F : ℝ → ℝ) (x : TorusSite N) : ℝ :=
  (N : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite N, F (lapSymbol (torusMomentum k)) * Real.cos (momentumDot (torusMomentum k) (torusRep x))

/-! ### The kernels on `ℤ³` -/

/-- The heat kernel `p_t(x)`, the kernel of `e^{tΔ}` (line 171). -/
def heatKernel (t : ℝ) (x : Site) : ℝ := laplaceKernel (fun s => Real.exp (-t * s)) x

/-- The kernel `A(x) = A(0,x)` of `A = (-Δ)^{α/2}`, the convolution operator with the symbol `ω` (lines 146–154). -/
def kineticKernel (ε : ℝ) (x : Site) : ℝ := laplaceKernel (fun s => s ^ (alphaExp ε / 2)) x

/-- The Green function `A⁻¹(x) = A⁻¹(0,x)` (line 150), the kernel with the symbol `1/ω`. At `p = 0` the integrand is `0` in Lean, on a null set. -/
def greenKernel (ε : ℝ) (x : Site) : ℝ := laplaceKernel (fun s => (s ^ (alphaExp ε / 2))⁻¹) x

/-- The constant `c_α = (α/2)/Γ(1 - α/2)` (e.subordination, line 173). -/
def subordConst (ε : ℝ) : ℝ := (alphaExp ε / 2) / Real.Gamma (1 - alphaExp ε / 2)

/-- For `R > 0`, the kernel `D_R(x) = c_α ∫_{R²}^∞ p_t(x) t^{-1-α/2} dt` of `D_R` (e.DR, line 179). -/
def cutKernel (ε R : ℝ) (x : Site) : ℝ :=
  subordConst ε * ∫ t in Set.Ioi (R ^ 2), heatKernel t x * t ^ (-1 - alphaExp ε / 2)

/-- For `R > 0`, the mass `d_R = ∑ₓ D_R(x) = R^{-α}/Γ(1 - α/2)` (e.DR, line 179). -/
def cutMass (ε R : ℝ) : ℝ := R ^ (-alphaExp ε) / Real.Gamma (1 - alphaExp ε / 2)

/-- The kernel `K_R(x)` of `K_R = e^{R²Δ}` (line 201). -/
def smoothingKernel (R : ℝ) (x : Site) : ℝ := heatKernel (R ^ 2) x

/-! ### The kernels on the torus -/

section Torus

variable (N : ℕ) [NeZero N]

/-- The heat kernel of the torus of side `N`. -/
def torusHeatKernel (t : ℝ) (x : TorusSite N) : ℝ := torusLaplaceKernel N (fun s => Real.exp (-t * s)) x

/-- The kernel of `A = (-Δ)^{α/2}` on the torus (lines 761, 5453). -/
def torusKineticKernel (ε : ℝ) (x : TorusSite N) : ℝ := torusLaplaceKernel N (fun s => s ^ (alphaExp ε / 2)) x

/-- The kernel of the inverse of `A` on the functions of mean zero on the torus (line 1083): the term of the momentum `0` is `0⁻¹ = 0`. -/
def torusGreenKernel (ε : ℝ) (x : TorusSite N) : ℝ := torusLaplaceKernel N (fun s => (s ^ (alphaExp ε / 2))⁻¹) x

/-- For `R > 0`, the kernel of `D_R` on the torus (lines 761, 5453). Its row sums are `d_R = cutMass ε R` on every torus. -/
def torusCutKernel (ε R : ℝ) (x : TorusSite N) : ℝ :=
  subordConst ε * ∫ t in Set.Ioi (R ^ 2), torusHeatKernel N t x * t ^ (-1 - alphaExp ε / 2)

/-- The kernel of `K_R = e^{R²Δ}` on the torus. -/
def torusSmoothingKernel (R : ℝ) (x : TorusSite N) : ℝ := torusHeatKernel N (R ^ 2) x

end Torus

/-! ### Checks -/

/-- The kernel of `A` is the convolution kernel with the symbol `ω = latticeSymbol ε` (e.symbol). -/
theorem kineticKernel_eq (ε : ℝ) (x : Site) :
    kineticKernel ε x = (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, latticeSymbol ε p * Real.cos (momentumDot p x) := rfl

/-- `torusRep x` is a representative of `x`. -/
theorem torusProj_torusRep {N : ℕ} (x : TorusSite N) : torusProj N (torusRep x) = x := by
  funext k
  simp [torusProj, torusRep]

theorem siteNorm_eq (x : Site) : siteNorm x = √(∑ k, (x k : ℝ) ^ 2) := by
  simp [siteNorm, siteToSpace, EuclideanSpace.norm_eq]

end Phi44Eps
