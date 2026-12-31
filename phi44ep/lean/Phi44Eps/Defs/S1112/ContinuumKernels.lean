module

public import Phi44Eps.Defs.S1112.SignedMeasures
public import Phi44Eps.Statements.S8.GaussianCutoff
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Kernels on `ℝ³`: heat kernel, and the free field with a cutoff

Paper `paper/phi44eps.tex`, lines 3862 (`k_r`), 4284–4315.

* `spaceHeatKernel r x = k_r(x) = (4πr²)^{-3/2} e^{-|x|²/(4r²)}`, the kernel of `e^{r²Δ}` on `ℝ³` (e.scal.llt).
* `cutDensity ε r = Q_r = α d_r k_r` (line 4284), with the Fourier transform `cutDensityFourier ε r q = α d_r e^{-r²|q|²}`.
* `freeCutFourier ε r q`: the function `(|q|^α + c_α ∫_{r²}^∞ e^{-t|q|²} t^{-1-α/2} dt)⁻¹`, the first formula of the paper (line 4307). The second one is a part of
  `FreeCutoffField.Stmt`.
* `freeCutDensity ε r`, `freeCutCov ε r`: the density `𝒢_r(x)` and the measure `𝒢_r`. The paper defines the measure by its Fourier transform. The transform is not
  integrable, so the density is the literal limit, as `s ↓ 0`, of the inverse Fourier transform with the factor `e^{-s|q|²}`. The limit exists for every `x ≠ 0`; that the
  measure has the paper's Fourier transform is part of the background statement `FreeCutoffField.Stmt`.
* The value `ε = 0`, that is `α = 3/2`, is allowed (lines 4520 ff.).
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps

/-- The heat kernel `k_r(x) = (4πr²)^{-3/2} e^{-|x|²/(4r²)}` of `ℝ³` at the time `r²` (line 3862), for `r > 0`. -/
def spaceHeatKernel (r : ℝ) (x : Space) : ℝ := (4 * Real.pi * r ^ 2) ^ (-(3 / 2) : ℝ) * Real.exp (-(‖x‖ ^ 2 / (4 * r ^ 2)))

/-- `Q_r(x) = α d_r (4πr²)^{-3/2} e^{-|x|²/(4r²)}` (line 4284), for `r > 0`. -/
def cutDensity (ε r : ℝ) (x : Space) : ℝ := alphaExp ε * cutMass ε r * spaceHeatKernel r x

/-- The Fourier transform `α d_r e^{-r²|q|²}` of `Q_r` (line 4284). -/
def cutDensityFourier (ε r : ℝ) (q : Space) : ℝ := alphaExp ε * cutMass ε r * Real.exp (-(r ^ 2 * ‖q‖ ^ 2))

/-- The Fourier transform of the covariance of the free field with the cutoff `r > 0` (line 4307),
`𝒢̂_r(q) = (|q|^α + c_α ∫_{r²}^∞ e^{-t|q|²} t^{-1-α/2} dt)⁻¹`. The integral is the multiplier of `D_r` (line 179), `cutMultiplier` of Section 8, at `|q|²`. -/
def freeCutFourier (ε r : ℝ) (q : Space) : ℝ := (‖q‖ ^ alphaExp ε + cutMultiplier ε r (‖q‖ ^ 2))⁻¹

/-- The density `𝒢_r(x)` of the covariance of the free field with the cutoff `r > 0` (line 4315): the inverse Fourier transform of `freeCutFourier ε r`, as the limit
`s ↓ 0` of `(2π)⁻³ ∫ e^{-s|q|²} 𝒢̂_r(q) cos(q·x) dq`. For `x ≠ 0` the limit exists. -/
def freeCutDensity (ε r : ℝ) (x : Space) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun s => (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, Real.exp (-(s * ‖q‖ ^ 2)) * freeCutFourier ε r q * Real.cos ⟪q, x⟫

/-- The covariance `𝒢_r` of the free field on `ℝ³` with the cutoff `r > 0`, a measure (line 4307). -/
def freeCutCov (ε r : ℝ) : Measure Space := volume.withDensity fun x => ENNReal.ofReal (freeCutDensity ε r x)

/-- The function `J_r = 𝒢_r * Q_r * 𝒢_r` (e.ampl.freeflow, line 4312). -/
def freeCutIncrement (ε r : ℝ) (x : Space) : ℝ := ∫ y, ∫ z, cutDensity ε r (x - y - z) ∂freeCutCov ε r ∂freeCutCov ε r

/-! ### Checks -/

theorem spaceHeatKernel_nonneg (r : ℝ) (x : Space) : 0 ≤ spaceHeatKernel r x := by unfold spaceHeatKernel; positivity

/-- At `q = 0` the transform is `1/d_r`, the total mass of `𝒢_r` (line 4310). -/
theorem freeCutFourier_zero {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) : freeCutFourier ε r 0 = (cutMass ε r)⁻¹ := by
  have h : alphaExp ε ≠ 0 := by unfold alphaExp; linarith
  simp [freeCutFourier, Real.zero_rpow h, cutMultiplier_zero hε hr]

end Phi44Eps
