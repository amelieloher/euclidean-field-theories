module

public import Phi44.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Operations on `ℤ⁴` used in the statements of Part I

Paper `paper/phi44.tex`, lines 76–80 and 171. The lattice `Site = ℤ⁴` and the fields `Field` are the carriers fixed in
`Phi44.Defs.Lattice`.

* `unitVec k` is `e_k`; `latticeGrad k φ x = ∇_kφ(x) = φ(x+e_k) − φ(x)` (line 79);
* `latticeLaplacian` is `Δ`, with `−Δ = ∇*∇` (line 79; checked in `neg_latticeLaplacian_eq_sum_adjoint`);
* `siteNorm`, `euclidNorm`: the Euclidean norms `|x|` on `ℤ⁴` and `|p|` on `ℝ⁴` (the paper's `|·|`, line 590). Mathlib's norm on
  `Fin 4 → ℝ` is the sup norm, so it is not used for `|·|`;
* `latticeSymbol p = ω(p) = 2∑_k(1 − cos p_k)`, the symbol of `−Δ` (line 171);
* `latticeGreen = G₀`, the Green function of `−Δ` on `ℤ⁴` (line 79), as the Fourier integral
  `G₀(x) = (2π)^{-4} ∫_{[-π,π]⁴} e^{ip·x}/ω(p) dp`. Its imaginary part vanishes because `ω` is even, so the integrand is written
  with `cos`. That this is the Green function (integrability of `1/ω`, `−ΔG₀ = δ₀`, `G₀ → 0` at infinity) is the background
  statement `Phi44.LatticeGreenFunction.Stmt`;
* `latticeFourier v p = v̂(p) = ∑_x e^{-ip·x} v(x)` for finitely supported `v` (line 171);
* `box n = [-n,n]⁴ ∩ ℤ⁴`, `centredBlock ℓ = {x : |x|_∞ < ℓ/2}` (line 151), the Euclidean ball `siteBall r`;
* `shiftField y φ = φ(· + y)`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace Phi44

/-- The unit vector `e_k` of `ℤ⁴` (line 79). -/
def unitVec (k : Fin 4) : Site := Pi.single k 1

/-- The discrete gradient `∇_kφ(x) = φ(x + e_k) − φ(x)` (line 79). -/
def latticeGrad (k : Fin 4) (φ : Field) (x : Site) : ℝ := φ (x + unitVec k) - φ x

/-- The adjoint `∇_k^*f(x) = f(x − e_k) − f(x)` of `∇_k` in `ℓ²(ℤ⁴)`. -/
def latticeGradAdjoint (k : Fin 4) (f : Field) (x : Site) : ℝ := f (x - unitVec k) - f x

/-- The lattice Laplacian `Δφ(x) = ∑_k (φ(x+e_k) + φ(x−e_k) − 2φ(x))`, so that `−Δ = ∇*∇` (line 79). -/
def latticeLaplacian (φ : Field) (x : Site) : ℝ :=
  ∑ k, (φ (x + unitVec k) + φ (x - unitVec k) - 2 * φ x)

/-- `−Δ = ∇*∇` (line 79). -/
theorem neg_latticeLaplacian_eq_sum_adjoint (φ : Field) (x : Site) :
    -latticeLaplacian φ x = ∑ k, latticeGradAdjoint k (latticeGrad k φ) x := by
  simp only [latticeLaplacian, latticeGradAdjoint, latticeGrad, sub_add_cancel]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The Euclidean norm `|x|` of a site. -/
def siteNorm (x : Site) : ℝ := √(∑ k, ((x k : ℝ)) ^ 2)

/-- The Euclidean norm `|p|` on `ℝ⁴ = Fin 4 → ℝ`. -/
def euclidNorm (p : Fin 4 → ℝ) : ℝ := √(∑ k, p k ^ 2)

/-- The pairing `p·x = ∑_k p_k x_k` of a momentum and a site. -/
def momentumDot (p : Fin 4 → ℝ) (x : Site) : ℝ := ∑ k, p k * (x k : ℝ)

/-- The symbol `ω(p) = 2∑_{k=1}^4 (1 − cos p_k)` of `−Δ` (line 171). -/
def latticeSymbol (p : Fin 4 → ℝ) : ℝ := 2 * ∑ k, (1 - Real.cos (p k))

/-- The Brillouin zone `[-π, π]⁴`. -/
def brillouinZone : Set (Fin 4 → ℝ) := Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)

/-- The Green function `G₀` of `−Δ` on `ℤ⁴` (line 79), `G₀(x) = (2π)^{-4} ∫_{[-π,π]⁴} cos(p·x)/ω(p) dp`.
At `p = 0` the integrand is `cos 0 / 0 = 0` in Lean, a null set. Junk value `0` if `1/ω` were not integrable; integrability and
the Green function property are `Phi44.LatticeGreenFunction.Stmt`, and integrability is asserted by every statement that reads
`latticeGreen` (through `Phi44.CriticalObjectsWellDefined`). -/
def latticeGreen (x : Site) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone, Real.cos (momentumDot p x) / latticeSymbol p

/-- The Fourier transform `v̂(p) = ∑_x e^{-ip·x} v(x)` of a finitely supported `v : ℤ⁴ → ℝ` (line 171). -/
def latticeFourier (v : Site →₀ ℝ) (p : Fin 4 → ℝ) : ℂ :=
  v.sum fun x a => (a : ℂ) * Complex.exp (-(Complex.I * (momentumDot p x : ℂ)))

/-- The pairing `∑_x v(x) φ(x)` of a finitely supported `v` with a field. -/
def finsuppPairing (v : Site →₀ ℝ) (φ : Field) : ℝ := v.sum fun x a => a * φ x

/-- The box `[-n, n]⁴ ∩ ℤ⁴`. -/
def box (n : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- The block `{x : |x|_∞ < ℓ/2}` of side `ℓ` centred at the origin (line 151, for odd `ℓ`). -/
def centredBlock (ℓ : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => (Finset.Icc (-(ℓ : ℤ)) ℓ).filter fun z => 2 * |z| < (ℓ : ℤ)

/-- The sites of the closed Euclidean ball of radius `r` centred at the origin. -/
def siteBall (r : ℕ) : Finset Site := (box r).filter fun x => siteNorm x ≤ r

/-- The translate `φ(· + y)` of a field. -/
def shiftField (y : Site) (φ : Field) : Field := fun x => φ (x + y)

end Phi44
