module

public import Phi44.Defs.P1.LatticeOps
public import Phi44.Defs.S7.Reference
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Small definitions for the background statements (foundations of Section 7)

Objects that the background statements of `Phi44.Fnd` need and that no other draft file defines. The carriers are those
of `Phi44.Defs.Lattice`; the operators on `ℤ⁴` (`unitVec`, `momentumDot`, `siteNorm`, `euclidNorm`, `brillouinZone`,
`latticeGreen`) come from `Phi44.Defs.P1.LatticeOps`, those on the torus (`laplacian`, `torusDist`, `wavePhase`,
`torusMomentum`, `blockAvg`, `aliasF`) from `Phi44.S7.Defs`.

* `stdGaussianField Y`: the standard Gaussian law on `Y → ℝ`, the law of the noise `ξ` of one level (paper line 592).
* `torusFourier f j = f̂(j) = ∑_x f(x) e^{-i q_j·x}` with the momentum `q_j = 2πj/N` of `wavePhase` (paper lines 171, 641–643).
* `fourierCoeff4 h z = ȟ(z) = (2π)⁻⁴ ∫_{[-π,π]⁴} h(q) e^{iq·z} dq` (paper line 660) and `fourierIntegral4 g u`, the same
  integral over `ℝ⁴` at a real point `u` (paper line 773: `j^∞(u)`).
* `complexStrip r = {q ∈ ℂ⁴ : |Im q|_∞ < r}` and `shiftedMomentum q q' = q + i q'` (paper lines 660–663).
* `l1Site z = |z|_1` on `ℤ⁴` (paper lines 588, 663).
* `randomWalkKernel j x = (I + Δ/8)^j(0, x)`, the probability that the simple random walk on `ℤ⁴` started at `0` is at `x`
  after `j` steps (paper line 710), by the recursion `p_{j+1}(x) = ⅛ ∑_k (p_j(x + e_k) + p_j(x - e_k))`.
* `siteBox a n = ∏_k [a_k, a_k + n_k)`, a box of `ℤ⁴`, and `boxEnergy U f`, the Dirichlet energy of `f` on the bonds inside
  `U` (the Laplacian with free boundary conditions, paper lines 681 and 1147).
* `liftSite z ∈ ℤ⁴`, the representative of a site of the torus of side `N ≥ 1` with coordinates in `[0, N)` (paper lines 710–715).
-/

@[expose] public section

open MeasureTheory

namespace Phi44

/-- The standard Gaussian law on `Y → ℝ`: independent standard Gaussian coordinates (the noise of one level, paper line 592). -/
noncomputable def stdGaussianField (Y : Type*) [Fintype Y] : Measure (Y → ℝ) :=
  Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1

/-- The discrete Fourier transform `f̂(j) = ∑_x f(x) e^{-i q_j·x}` on the torus of side `N`, with the momentum `q_j = 2πj/N` and
the phase `q_j·x = wavePhase j x` (paper lines 171, 641–643). -/
noncomputable def torusFourier {N : ℕ} [NeZero N] (f : TorusSite N → ℂ) (j : TorusSite N) : ℂ :=
  ∑ x, f x * Complex.exp (-(wavePhase j x * Complex.I))

/-- The Fourier coefficient `ȟ(z) = (2π)⁻⁴ ∫_{[-π,π]⁴} h(q) e^{iq·z} dq` of a `2π`-periodic function `h` on `ℝ⁴`, at `z ∈ ℤ⁴`
(paper line 660). -/
noncomputable def fourierCoeff4 (h : (Fin 4 → ℝ) → ℂ) (z : Site) : ℂ :=
  ((2 * Real.pi)⁻¹ ^ 4 : ℝ) * ∫ q in brillouinZone, h q * Complex.exp (momentumDot q z * Complex.I)

/-- The inverse Fourier integral `(2π)⁻⁴ ∫_{ℝ⁴} g(q) e^{iq·u} dq` at a point `u ∈ ℝ⁴` (paper line 773, `j^∞(u)`). -/
noncomputable def fourierIntegral4 (g : (Fin 4 → ℝ) → ℂ) (u : Fin 4 → ℝ) : ℂ :=
  ((2 * Real.pi)⁻¹ ^ 4 : ℝ) * ∫ q, g q * Complex.exp ((∑ k, q k * u k : ℝ) * Complex.I)

/-- The complex strip `{q ∈ ℂ⁴ : |Im q_k| < r for every k}` (paper line 660: `|Im q|_∞ < 2ϱ̂`). -/
def complexStrip (r : ℝ) : Set (Fin 4 → ℂ) := {q | ∀ k, |(q k).im| < r}

/-- The complex momentum `q + i q'` with real part `q` and imaginary part `q'` (paper lines 663, 777). -/
noncomputable def shiftedMomentum (q q' : Fin 4 → ℝ) : Fin 4 → ℂ := fun k => (q k : ℂ) + (q' k : ℂ) * Complex.I

/-- The graph norm `|z|_1 = ∑_k |z_k|` of a site of `ℤ⁴` (paper lines 588, 662). -/
def l1Site (z : Site) : ℝ := ∑ k, |(z k : ℝ)|

/-- `randomWalkKernel j x = (I + Δ/8)^j(0, x)` on `ℤ⁴` (paper line 710): the probability that the simple random walk started at
`0` is at `x` after `j` steps. Recursion: `p_0 = δ_0`, `p_{j+1}(x) = ⅛ ∑_k (p_j(x + e_k) + p_j(x - e_k))`, which is
`(I + Δ/8) p_j` since `(I + Δ/8) f(x) = ⅛ ∑_k (f(x + e_k) + f(x - e_k))`. -/
noncomputable def randomWalkKernel : ℕ → Site → ℝ
  | 0, x => if x = 0 then 1 else 0
  | j + 1, x => (1 / 8 : ℝ) * ∑ k, (randomWalkKernel j (x + unitVec k) + randomWalkKernel j (x - unitVec k))

/-- The box `∏_k [a_k, a_k + n_k)` of `ℤ⁴`. -/
def siteBox (a : Site) (n : Fin 4 → ℕ) : Finset Site :=
  Fintype.piFinset fun k => Finset.Ico (a k) (a k + n k)

/-- The Dirichlet energy `∑ (f(x + e_k) - f(x))²` of `f` over the bonds `{x, x + e_k}` with both ends in `U`: the form of the
Laplacian of `U` with free (Neumann) boundary conditions (paper lines 681, 1147). -/
noncomputable def boxEnergy (U : Finset Site) (f : Site → ℝ) : ℝ :=
  ∑ x ∈ U, ∑ k, if x + unitVec k ∈ U then (f (x + unitVec k) - f x) ^ 2 else 0

/-- The representative in `ℤ⁴` of a site of the torus of side `N ≥ 1`, with coordinates in `[0, N)` (used for the periodisation
at paper lines 710–715). The side is positive (`NeZero N`): for `N = 0`, `ZMod 0 = ℤ` and `val` would be the absolute value. -/
def liftSite {N : ℕ} [NeZero N] (z : TorusSite N) : Site := fun k => ((z k).val : ℤ)

/-! ### Checks of the definitions -/

/-- Check of `randomWalkKernel`: the walk starts at the origin. -/
theorem randomWalkKernel_zero (x : Site) : randomWalkKernel 0 x = if x = 0 then 1 else 0 := rfl

/-- Check of `randomWalkKernel`: its values are nonnegative. -/
theorem randomWalkKernel_nonneg (j : ℕ) (x : Site) : 0 ≤ randomWalkKernel j x := by
  induction j generalizing x with
  | zero => simp only [randomWalkKernel]; split_ifs <;> norm_num
  | succ j ih =>
    simp only [randomWalkKernel]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => add_nonneg (ih _) (ih _))

/-- Check of `l1Site`: the graph norm is nonnegative. -/
theorem l1Site_nonneg (z : Site) : 0 ≤ l1Site z := Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Check of `siteBox`: a box with `n_k` sites in the direction `k` has `∏_k n_k` sites. -/
theorem card_siteBox (a : Site) (n : Fin 4 → ℕ) : (siteBox a n).card = ∏ k, n k := by
  simp [siteBox, Fintype.card_piFinset]

/-- Check of `stdGaussianField`: it is a probability measure. -/
instance isProbabilityMeasure_stdGaussianField (Y : Type*) [Fintype Y] :
    IsProbabilityMeasure (stdGaussianField Y) := by
  unfold stdGaussianField; infer_instance

/-- Check of `boxEnergy`: the Dirichlet energy is nonnegative. -/
theorem boxEnergy_nonneg (U : Finset Site) (f : Site → ℝ) : 0 ≤ boxEnergy U f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Check of `liftSite`: the representative projects back to the site. -/
theorem liftSite_cast {N : ℕ} [NeZero N] (z : TorusSite N) (k : Fin 4) : ((liftSite z k : ℤ) : ZMod N) = z k := by
  simp [liftSite]

end Phi44
