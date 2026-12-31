module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Section 16: sizes of observations, kernels of range `R`, the operators `K_s^{1/2}` on the torus

Paper `paper/phi44eps.tex`, lines 6006–6021, 6639–6656.

* `obsSize ε R x h = ς_{R,x}(h)` (e.obs.size, line 6008).
* `decayWeight c R x = e^{-c|x|/R}`; the paper's `e_R` (line 6013) is `decayWeight c₁ R`, with the constant `c₁` that is fixed once for Sections 16 to 18. It is a
  parameter of the statements: each holds for all sufficiently small `c₁ > 0`, with a constant `C` that may depend on `c₁`.
* `HasRange c₁ R q k`: "the kernel `k ≥ 0` has range `R`" and `∑ₓ k(x) e^{2c₁|x|/R} ≤ q`; the paper's "range `R` and mass `O(q)`" (line 6013) is
  `HasRange c₁ R (C * q) k`.
* A convolution kernel `k` on the torus acts through Mathlib's matrix `Matrix.circulant k`, with the entries `k(x - y)`; so `k * f` is `circulant k *ᵥ f`.
  An inequality between two operators "is meant for their quadratic forms" (line 5999): it is Mathlib's order `≤` of matrices (`open scoped MatrixOrder`),
  `A ≤ B ↔ (B - A).PosSemidef`.
-/

@[expose] public noncomputable section

open scoped Matrix

namespace Phi44Eps

variable {N : ℕ} [NeZero N]

/-- The size `ς_{R,x}(h) = 1 + sup_z R^{(3+α)/2} |h(z)| / (log(e + |z-x|/R))^{1/2}` of a function on the torus (e.obs.size, line 6008), for `R > 0`. The supremum is over
the finitely many sites of the torus, and the logarithm is at least one. -/
def obsSize (ε R : ℝ) (x : TorusSite N) (h : TorusField N) : ℝ :=
  1 + ⨆ z : TorusSite N, R ^ ((3 + alphaExp ε) / 2) * |h z| / √(Real.log (Real.exp 1 + torusNorm (z - x) / R))

/-- The weight `e^{-c|x|/R}`; for `c = c₁` it is `e_R(x)` (line 6013). -/
def decayWeight (c R : ℝ) (x : TorusSite N) : ℝ := Real.exp (-(c * torusNorm x / R))

/-- The kernel `k` is nonnegative, has the range `R` and the mass `q`: `∑ₓ k(x) e^{2c₁|x|/R} ≤ q` (line 6013). -/
def HasRange (c₁ R q : ℝ) (k : TorusField N) : Prop :=
  (∀ x, 0 ≤ k x) ∧ ∑ x, k x * Real.exp (2 * c₁ * torusNorm x / R) ≤ q

/-- `|f|² = ∑ₓ f(x)²`. -/
def sqNorm (f : TorusField N) : ℝ := ∑ x, f x ^ 2

/-- `|b|_*² = ∑ₓ e^{2c|x-x₀|/R} b(x)²` (line 6578), with `c = c₂ = c₁/8` in the paper. -/
def starNormSq (c R : ℝ) (x₀ : TorusSite N) (b : TorusField N) : ℝ := ∑ x, Real.exp (2 * c * torusNorm (x - x₀) / R) * b x ^ 2

/-- `x ↦ |f(x)|`. -/
def absField (f : TorusField N) : TorusField N := fun x => |f x|

variable (N) in
/-- The matrix of `K_s = e^{s²Δ}` on the torus (line 201). -/
def smoothMatrix (s : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ := Matrix.circulant (torusSmoothingKernel N s)

variable (N) in
/-- The kernel of `K_s^{1/2} = e^{s²Δ/2}` on the torus (line 6017). -/
def halfSmoothKernel (s : ℝ) : TorusField N := torusHeatKernel N (s ^ 2 / 2)

variable (N) in
/-- The matrix of `K_s^{1/2} = e^{s²Δ/2}` on the torus (line 6017). -/
def halfSmoothMatrix (s : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ := Matrix.circulant (halfSmoothKernel N s)

/-! ### Checks -/

private theorem one_le_log_weight (y : ℝ) (hy : 0 ≤ y) : 1 ≤ Real.log (Real.exp 1 + y) := by
  have h : Real.exp 1 ≤ Real.exp 1 + y := by linarith
  simpa using Real.log_le_log (Real.exp_pos 1) h

omit [NeZero N] in
/-- `ς ≥ 1`. -/
theorem one_le_obsSize {ε R : ℝ} (hR : 0 ≤ R) (x : TorusSite N) (h : TorusField N) : 1 ≤ obsSize ε R x h := by
  have : 0 ≤ ⨆ z : TorusSite N, R ^ ((3 + alphaExp ε) / 2) * |h z| / √(Real.log (Real.exp 1 + torusNorm (z - x) / R)) :=
    Real.iSup_nonneg fun z => div_nonneg (mul_nonneg (Real.rpow_nonneg hR _) (abs_nonneg _)) (Real.sqrt_nonneg _)
  unfold obsSize
  linarith

/-- The size bounds the function: `R^{(3+α)/2} |h(z)| ≤ ς_{R,x}(h) (log(e + |z-x|/R))^{1/2}`. -/
theorem abs_le_obsSize {ε R : ℝ} (hR : 0 < R) (x z : TorusSite N) (h : TorusField N) :
    R ^ ((3 + alphaExp ε) / 2) * |h z| ≤ obsSize ε R x h * √(Real.log (Real.exp 1 + torusNorm (z - x) / R)) := by
  have hw : 0 < √(Real.log (Real.exp 1 + torusNorm (z - x) / R)) :=
    Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (one_le_log_weight _ (div_nonneg (norm_nonneg _) hR.le)))
  rw [← div_le_iff₀ hw]
  have h1 := le_ciSup (f := fun z : TorusSite N => R ^ ((3 + alphaExp ε) / 2) * |h z| / √(Real.log (Real.exp 1 + torusNorm (z - x) / R)))
    (Set.finite_range _).bddAbove z
  unfold obsSize
  linarith

end Phi44Eps
