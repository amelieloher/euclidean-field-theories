module

public import Phi44Eps.Statements.S9.ObservationBounds
public import Phi44Eps.Statements.S8.GaussianCutoff
public import Phi44Eps.Defs.S16.Sizes
public import Phi44Eps.Defs.P1a.Scaling
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Section 20: the levels of a block and the operators (paper, lines 8641, 8656–8712, 8798, 8814–8821, 8991, 9027)

**The data.** `LowerBlock` bundles `ε, g, λ`, the side `N` of the torus, the length `r₀` of the block and the exponent `c_Ξ` in `Ξ = ε^{-c_Ξ}` (line 8695). `B.K = ⌈ε^{-1/2}⌉`, `B.len t = r_t = r₀ e^{-t}`. The levels are
real numbers; a block has the levels `-1 ≤ t ≤ K-1`, and `B.last = K - 1`.

**The operators.** All operators of the section are functions of `-Δ` on the torus (line 8838). An operator is given by its *symbol*, a function `X ↦ S(X)` of the value `X` of `-Δ`; `B.op S` is its kernel (`torusLaplaceKernel` of
the core) and `B.mat S` its matrix with the entries `(op S)(x - y)`. So a product of operators is the product of the symbols, and the paper's formulas are read as formulas for symbols. That this is a calculus of convolution
operators, and that the symbols of `A`, `D_t`, `e^{r_t²Δ}` give the kernels of the core, is `TorusFunctionalCalculus.Stmt` in `S20/KernelStatements`.

* `symA = X^{α/2}` (`A`), `symD t` (`D_t`), `symHeat t` (`e^{r_t²Δ}`), `symG t` (`G_t⁰ = (A+D_t)⁻¹`), `symF t` (`f_t`), `symk t` (`k_t`), `symU s t` (`𝒰⁰_{s,t}`), `symKer s t` (`𝒦_{s,t}`), `symCov s t` (`𝒞_{s,t}`),
  `symCovU t t'` (`𝒞ᵘ_{t,t'}`), `symPsi s t` (`Ψ_{s,t}`).
* `bump` is the cutoff function `ϑ`: "smooth and nonincreasing, with `ϑ = 1` on `[0,1]` and `ϑ = 0` on `[2,∞)`" (line 8695). The paper allows every such function; here it is the explicit one `Real.smoothTransition (2 - x)`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps

/-- The cutoff function `ϑ` (line 8695), one explicit function: `1` for `x ≤ 1`, `0` for `x ≥ 2`, smooth and nonincreasing. -/
def bump (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

/-- `f̂(X) = e^{-X^{α/2}} (1 - ϑ(ΞX)) ϑ(X/Ξ)` (e.lower.u, line 8699). -/
def cubicProfile (ε Ξ X : ℝ) : ℝ := Real.exp (-X ^ (alphaExp ε / 2)) * (1 - bump (Ξ * X)) * bump (X / Ξ)

/-- The data of one block (lines 8641, 8656–8658, 8695): `ε`, `g`, the mass `λ`, the side `N` of the torus, the length `r₀`, and the exponent `c_Ξ`. The conditions on these data are in `LowerBlock.Setting`. -/
structure LowerBlock where
  /-- The parameter `ε`; `α = (3 + ε)/2`. -/
  ε : ℝ
  /-- The coupling. -/
  g : ℝ≥0∞
  /-- The mass `λ`. -/
  lam : ℝ
  /-- The side of the torus. -/
  N : ℕ
  [neZero : NeZero N]
  /-- The length `r₀`. -/
  r₀ : ℝ
  /-- The exponent `c_Ξ` in `Ξ = ε^{-c_Ξ}`. -/
  cΞ : ℝ

attribute [instance] LowerBlock.neZero

namespace LowerBlock

variable (B : LowerBlock)

/-- A function on the torus of the block. -/
abbrev Fld : Type := TorusField B.N

/-- A matrix indexed by the sites of the torus of the block. -/
abbrev Mat : Type := Matrix (TorusSite B.N) (TorusSite B.N) ℝ

/-- The exponent `α`. -/
def α : ℝ := alphaExp B.ε

/-- `K = ⌈ε^{-1/2}⌉`, the number of e-folds of a block (line 8641). -/
def K : ℕ := ⌈B.ε ^ (-(1 / 2) : ℝ)⌉₊

/-- The last level `K - 1` of the block. -/
def last : ℝ := (B.K : ℝ) - 1

/-- `Ξ = ε^{-c_Ξ}` (line 8695). -/
def Ξ : ℝ := B.ε ^ (-B.cΞ)

/-- The length `r_t = r₀ e^{-t}` of the level `t` (line 8658). -/
def len (t : ℝ) : ℝ := B.r₀ * Real.exp (-t)

/-- `d_t`, the mass of `D_t` (line 8658). -/
def d (t : ℝ) : ℝ := cutMass B.ε (B.len t)

/-- `g_*` for the parameter `ε` of the block (line 8656): the fixed point coupling of Section 10, the literal limit `fixedCoupling ε`. -/
def gStar : ℝ := fixedCoupling B.ε

/-- `σ_t = 3 α g_* r_t^{-ε} (Ξ r_t)^α` (e.lower.psi, line 8710). -/
def σ (t : ℝ) : ℝ := 3 * B.α * B.gStar * B.len t ^ (-B.ε) * (B.Ξ * B.len t) ^ B.α

/-! ### Functions of `-Δ` -/

/-- The kernel of the operator `S(-Δ)` on the torus of the block. -/
def op (S : ℝ → ℝ) : B.Fld := torusLaplaceKernel B.N S

/-- The matrix of the operator `S(-Δ)`, with the entries `(op S)(x - y)`. -/
def mat (S : ℝ → ℝ) : B.Mat := Matrix.circulant (B.op S)

/-- The symbol of `A = (-Δ)^{α/2}`. -/
def symA (X : ℝ) : ℝ := X ^ (B.α / 2)

/-- The symbol of `D_t`. -/
def symD (t X : ℝ) : ℝ := cutMultiplier B.ε (B.len t) X

/-- The symbol of `e^{r_t²Δ}`. -/
def symHeat (t X : ℝ) : ℝ := Real.exp (-(B.len t ^ 2 * X))

/-- The symbol of `G_t⁰ = (A + D_t)⁻¹` (line 8798). For `X ≥ 0` the denominator is positive. -/
def symG (t X : ℝ) : ℝ := (B.symA X + B.symD t X)⁻¹

/-- The symbol of `f_t = f̂(-(Ξ r_t)² Δ)` (e.lower.u, line 8699). -/
def symF (t X : ℝ) : ℝ := cubicProfile B.ε B.Ξ ((B.Ξ * B.len t) ^ 2 * X)

/-- The symbol of `k_t = d_t⁻¹ D_t f_t` (e.lower.k, line 8704). -/
def symk (t X : ℝ) : ℝ := (B.d t)⁻¹ * B.symD t X * B.symF t X

/-- The symbol of `𝒰⁰_{s,t} = e^{-α(t-s)} (A + D_t)(A + D_s)⁻¹` (line 8814). -/
def symU (s t X : ℝ) : ℝ := Real.exp (-(B.α * (t - s))) * (B.symA X + B.symD t X) * B.symG s X

/-- The symbol of `𝒦_{s,t} = f_t 𝒰⁰_{s,t} e^{r_s²Δ}` (e.lower.KC, line 8821). -/
def symKer (s t X : ℝ) : ℝ := B.symF t X * B.symU s t X * B.symHeat s X

/-- The symbol of `𝒞_{s,t} = d_t⁻¹ f_t (A + D_t)(D_s - D_0)(A + D_0)⁻¹` (e.lower.KC, line 8821). -/
def symCov (s t X : ℝ) : ℝ := (B.d t)⁻¹ * B.symF t X * (B.symA X + B.symD t X) * (B.symD s X - B.symD 0 X) * B.symG 0 X

/-- The symbol of `𝒞ᵘ_{t,t'}` (line 8991): "For `t' ≤ t` let `𝒞ᵘ_{t,t'} = 𝒞ᵘ_{t',t}` be the kernel of `d_{t'}⁻¹ f_{t'} 𝒞_{t',t}`." With the smaller level `min t t'` and the larger one `max t t'` the formula is symmetric. -/
def symCovU (t t' X : ℝ) : ℝ := (B.d (min t t'))⁻¹ * B.symF (min t t') X * B.symCov (min t t') (max t t') X

/-- The symbol of `Ψ_{s,t} = d_t⁻¹ f_t (A + D_t)((A + D_0)⁻¹ - (A + D_s)⁻¹)` (line 9027). -/
def symPsi (s t X : ℝ) : ℝ := (B.d t)⁻¹ * B.symF t X * (B.symA X + B.symD t X) * (B.symG 0 X - B.symG s X)

/-- The kernel `f_t(x)`. -/
def fKer (t : ℝ) : B.Fld := B.op (B.symF t)

/-- The kernel `k_t(x)`; `∂_y u_t(x) = k_t(x - y)` (e.lower.k). -/
def kKer (t : ℝ) : B.Fld := B.op (B.symk t)

/-! ### Norms -/

/-- `|∇v|²`, the sum over the sites and the three directions of the squares of the lattice differences (line 8662). -/
def sqGrad (v : B.Fld) : ℝ := ∑ i : Fin 3, sqNorm (torusDiff i v)

/-- `|∇v(x)|`, the Euclidean norm of the lattice gradient at the site `x`. -/
def gradAt (v : B.Fld) (x : TorusSite B.N) : ℝ := √(∑ i : Fin 3, torusDiff i v x ^ 2)

/-- `ρ_t(x) = 1 + |h_t|_{r_t,x}` as a function of the observation `h_t = k` (line 8714). -/
def ρ (t : ℝ) (k : B.Fld) (x : TorusSite B.N) : ℝ := 1 + torusSourceAmplitude B.N B.ε (B.len t) x k

/-- `u_t = d_t⁻¹ f_t h_t` as a function of the observation `h_t = k` (e.lower.u, line 8699). -/
def u (t : ℝ) (k : B.Fld) : B.Fld := (B.d t)⁻¹ • (B.mat (B.symF t) *ᵥ k)

/-! ### Checks -/

/-- The level `t + s` of a block with the length `r₀` is the level `s` of the block with the length `r_t`. -/
theorem len_add (t s : ℝ) : B.len (t + s) = B.len t * Real.exp (-s) := by
  rw [len, len, neg_add, Real.exp_add, mul_assoc]

@[simp] theorem len_zero : B.len 0 = B.r₀ := by simp [len]

theorem len_pos (h : 0 < B.r₀) (t : ℝ) : 0 < B.len t := mul_pos h (Real.exp_pos _)

theorem symCovU_comm (t t' : ℝ) : B.symCovU t t' = B.symCovU t' t := by
  funext X
  simp only [symCovU, min_comm t t', max_comm t t']

/-- `Ψ_{0,t} = 0` (e.lower.exact, line 9031). -/
theorem symPsi_zero (t : ℝ) : B.symPsi 0 t = 0 := by
  funext X
  simp [symPsi]

/-- `f_t` contains no long waves: its symbol vanishes for `Ξ (Ξ r_t)² X ≤ 1`, so its kernel has the sum zero. -/
theorem symF_eq_zero {t X : ℝ} (h : B.Ξ * ((B.Ξ * B.len t) ^ 2 * X) ≤ 1) : B.symF t X = 0 := by
  have : bump (B.Ξ * ((B.Ξ * B.len t) ^ 2 * X)) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [symF, cubicProfile, this]

end LowerBlock

theorem bump_of_le_one {x : ℝ} (h : x ≤ 1) : bump x = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem bump_of_two_le {x : ℝ} (h : 2 ≤ x) : bump x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

end Phi44Eps
