module

public import Phi44.Defs.S7.ReferenceZ4
public import Phi44.Defs.S8a.Tensor
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The kernels of Section 8 on `ℤ⁴` (paper lines 790, 1661–1667, 1740, 1790, 2138–2170)

The chain on `ℤ⁴` is that of `S7/Defs/ReferenceZ4` (kernels defined by their symbols); nothing is redefined here. A
convolution on `ℤ⁴` is given by its kernel `x ↦ F(0, x)`; the second moment of it is `secondMomentZ4` (`Tensor`).

* `refInvDerivTZ4 b m ν t x = ∂_t (C_m^∞)⁻¹(ν, t)(0, x)`, the derivative within `[0, ∞)` (one-sided at `t = 0`, as in
  `GaussianReference.onZ4.Stmt`), and `refInvDerivNuZ4 b m ν t x = ∂_ν (C_m^∞)⁻¹(ν, t)(0, x)`. They are the counterparts of
  `refInvDerivT`, `refInvDerivNu` of `S7/Defs/ReferenceLaw`.
* `levelZeroCovZ4 b m ν t x y = 𝒞_m^∞(x, y)`, `𝒞_m = J_{0,m} C_m J_{0,m}*` (line 1663), for sites `x`, `y` at level zero: the sum
  over pairs of sites at level `m`.
* `stepDecreaseZ4 b m ν t k x y = D^{(k)}_m(x, y)` on `ℤ⁴` (line 1790), the chain having the mass `t` at level `m` and `b²t` at
  level `m + 1`.

The `tsum`s and derivatives are literal formulas; `StepKernels.onZ4.Stmt` and `ReferenceTotals.onZ4.Stmt` conclude the
summability and the differentiability.
-/

@[expose] public section

namespace Phi44

variable (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ)

/-- `∂_t (C_m^∞)⁻¹(ν, t)(0, x)` within `t ≥ 0` (paper lines 790, 1740, 2140). -/
noncomputable def refInvDerivTZ4 (x : Site) : ℝ := derivWithin (fun t' => refInvZ4 b m ν t' x) (Set.Ici 0) t

/-- `∂_ν (C_m^∞)⁻¹(ν, t)(0, x)` (paper lines 790, 1740, 2140). -/
noncomputable def refInvDerivNuZ4 (x : Site) : ℝ := deriv (fun ν' => refInvZ4 b m ν' t x) ν

/-- `𝒞_m^∞(x, y) = ∑_{u,v} J_{0,m}^∞(x, u) C_m^∞(u, v) J_{0,m}^∞(y, v)` for sites `x`, `y` of `ℤ⁴` at level zero
(paper lines 1661–1667). -/
noncomputable def levelZeroCovZ4 (x y : Site) : ℝ :=
  ∑' uv : Site × Site, condMeanZ4 b 0 m ν t x uv.1 * refCovKernelZ4 b m ν t (uv.2 - uv.1) * condMeanZ4 b 0 m ν t y uv.2

/-- `D^{(k)}_m(x, y) = 𝒞_m^∞(x, y)^k - 𝒞_{m+1}^∞(x, y)^k`, with `𝒞_m` at `(ν, t)` and `𝒞_{m+1}` at `(ν, b²t)` (paper line 1790,
read on `ℤ⁴`). -/
noncomputable def stepDecreaseZ4 (k : ℕ) (x y : Site) : ℝ :=
  levelZeroCovZ4 b m ν t x y ^ k - levelZeroCovZ4 b (m + 1) ν ((b : ℝ) ^ 2 * t) x y ^ k

end Phi44
