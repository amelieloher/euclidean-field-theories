module

public import Phi44Eps.Defs.S20.Trial
public import Phi44Eps.Statements.P1a.LateCoupling

/-!
# Section 20: the operators, Lemma 20.5 (paper, lines 8814–8864)

`TorusFunctionalCalculus.Stmt`, `CutKernelSize.Stmt` and `FreePropagator.Stmt` are background on functions of `-Δ`. Lemma 20.5 and the two displays after it need only `1 ≤ r_{K-1}` and `r₀ ≤ n` and neither the mass nor a good torus:
`ForLowerLengths`. They apply in the setting of the section, where `r_{K-1} ≥ R_g ≥ 1` and `r₀ ≤ R ≤ n`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

/-- The order of the constants (`ForLowerBlocks`) for statements on the operators alone: they hold for all blocks with `1 ≤ r_{K-1}` and `r₀ ≤ n`. -/
def ForLowerLengths (P : ℝ → LowerBlock → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ cΞ ∈ Set.Ioo (0 : ℝ) 1, ∃ εstar : ℝ, 0 < εstar ∧ ∀ B : LowerBlock, B.cΞ = cΞ → 0 < B.ε → B.ε < εstar → 1 ≤ B.len B.last → B.r₀ ≤ B.N → P C B

/-- **Functions of the Laplacian of the torus** (background; line 8838 "All operators are functions of `-Δ`"). The matrix of `S(-Δ)T(-Δ)` is the product of the matrices, for all functions `S`, `T`; the kernel of `1` is the unit; the sum of a kernel
is its symbol at `0`; kernels are even. `D_r` is the function `cutMultiplier ε r` of `-Δ`, it is positive, at most `d_r`, and `r ∂_r D̂_r = -α d_r e^{-r²X}` (e.DR), that is `∂_t D_t = α d_t e^{r_t²Δ}` in levels (line 8658). -/
def TorusFunctionalCalculus.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N],
    (∀ S T : ℝ → ℝ, Matrix.circulant (torusLaplaceKernel N S) * Matrix.circulant (torusLaplaceKernel N T) = Matrix.circulant (torusLaplaceKernel N (S * T))) ∧
    (∀ x : TorusSite N, torusLaplaceKernel N 1 x = if x = 0 then 1 else 0) ∧
    (∀ S : ℝ → ℝ, ∑ x, torusLaplaceKernel N S x = S 0 ∧ ∀ x, torusLaplaceKernel N S (-x) = torusLaplaceKernel N S x) ∧
    ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ r : ℝ, 0 < r →
      torusCutKernel N ε r = torusLaplaceKernel N (cutMultiplier ε r) ∧
      ∀ X : ℝ, 0 ≤ X → 0 < cutMultiplier ε r X ∧ cutMultiplier ε r X ≤ cutMass ε r ∧
        HasDerivAt (fun r' => cutMultiplier ε r' X) (-(alphaExp ε * cutMass ε r * Real.exp (-(r ^ 2 * X))) / r) r

/-- **The kernel of `D_r` on the torus** (background, from e.DR; used at lines 9060, 9237): for `1 ≤ r ≤ n` it is nonnegative with the sum `d_r`, its first moment is at most `C r d_r` (since `α > 1`), and
`D_r(x) ≤ C d_r r⁻³ (1 + |x|/r)^{-3-α}`, which is "`D_0 ≤ C d_0 l_0`" of line 9237. The first moment does not need `r ≤ n`. -/
def CutKernelSize.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ r : ℝ, 1 ≤ r →
    (∀ x : TorusSite N, 0 ≤ torusCutKernel N ε r x) ∧ ∑ x : TorusSite N, torusCutKernel N ε r x = cutMass ε r ∧
    ∑ x : TorusSite N, torusNorm x * torusCutKernel N ε r x ≤ C * r * cutMass ε r ∧
    (r ≤ N → ∀ x : TorusSite N, torusCutKernel N ε r x ≤ C * cutMass ε r * (r ^ (-3 : ℝ) * (1 + torusNorm x / r) ^ (-3 - alphaExp ε)))

/-- **The free propagator `𝒰⁰_{s,t}`** (e.lower.U0 and line 8819, a fact without a number). Paper: "`∂_t 𝒰⁰_{s,t} = -α 𝒰⁰_{s,t} + α e^{r_t²Δ} d_t G_t⁰ 𝒰⁰_{s,t}`, `𝒰⁰_{s,s} = 1`. The kernels of `e^{r_t²Δ}` and `G_t⁰` are nonnegative, so the
kernel of `𝒰⁰_{s,t}` is nonnegative. Its sum is one, and its moments of order `m` are at most `C_m r_s^m`."

Form. For all levels `s ≤ t` with `r_t ≥ 1`. The three kernels are functions of `-Δ`; the equation holds at every site. -/
def FreePropagator.Stmt : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → 0 < B.r₀ → ∀ s t : ℝ, s ≤ t → 1 ≤ B.len t →
    (∀ x, HasDerivAt (fun t' => B.op (B.symU s t') x)
      (B.op (fun X => -B.α * B.symU s t X + B.α * B.symHeat t X * (B.d t * B.symG t X) * B.symU s t X) x) t) ∧
    (∀ x, B.op (B.symU s s) x = if x = 0 then 1 else 0) ∧
    (∀ x, 0 ≤ B.op (B.symHeat t) x ∧ 0 ≤ B.op (B.symG t) x ∧ 0 ≤ B.op (B.symU s t) x) ∧
    ∑ x, B.op (B.symU s t) x = 1 ∧
    ∑ x, torusNorm x ^ m * B.op (B.symU s t) x ≤ C * B.len s ^ m

/-- **Lemma 20.5, Kernels** (`l.lower.kernels`, line 8826). Paper: "Let `0 ≤ s ≤ t ≤ K-1` and `N, j ≥ 1`. The exponents `C` may depend on `N` and `j`.
(i) `|f_t(x)| + |k_t(x)| + r_t|∇k_t(x)| ≤ Ξ^C r_t⁻³ (1+|x|/r_t)^{-N}`.
(ii) `∑ₓ |(f_t 𝒰⁰_{s,t})(x)| (1+|x|/r_s)^N ≤ Ξ^C e^{-α(t-s)}`.
(iii) `|𝒦_{s,t}(x)| + |𝒞_{s,t}(x)| + r_s|∇𝒞_{s,t}(x)| ≤ Ξ^C e^{-j(t-s)} r_s⁻³ (1+|x|/r_s)^{-N}`. Both kernels are convolutions of `e^{r_s²Δ}` with a function whose `ℓ¹` norm is at most `Ξ^C`.
All these kernels have the sum zero, and `f_t f_{t'} = 0` if `|t-t'| > log(2Ξ)`."

Form. `M` is the paper's `N` (here `N` is the side of the torus); `M = 0` and `j = 0` are allowed. `|x|` is the periodic distance. For `𝒦_{s,t} = (f_t 𝒰⁰_{s,t}) e^{r_s²Δ}` the `ℓ¹` norm of the function is at most `Ξ^C e^{-α(t-s)}`, by (ii); this is stated
because the paper uses it at line 9115 ("with functions whose `ℓ¹` norms are at most `Ξ^C e^{-(t-s)}` and `Ξ^C`"). `f_t f_{t'} = 0` is an equation for the convolution. -/
def LowerKernels.Stmt : Prop :=
  ∀ M j : ℕ, ForLowerLengths fun C B => ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last →
    (∀ x, |B.fKer t x| + |B.kKer t x| + B.len t * B.gradAt (B.kKer t) x ≤ B.Ξ ^ C * B.len t ^ (-3 : ℝ) / (1 + torusNorm x / B.len t) ^ M) ∧
    ∑ x, |B.op (B.symF t * B.symU s t) x| * (1 + torusNorm x / B.len s) ^ M ≤ B.Ξ ^ C * Real.exp (-(B.α * (t - s))) ∧
    (∀ x, |B.op (B.symKer s t) x| + |B.op (B.symCov s t) x| + B.len s * B.gradAt (B.op (B.symCov s t)) x ≤
      B.Ξ ^ C * Real.exp (-(j * (t - s))) * B.len s ^ (-3 : ℝ) / (1 + torusNorm x / B.len s) ^ M) ∧
    (∃ q : B.Fld, ∑ x, |q x| ≤ B.Ξ ^ C * Real.exp (-(B.α * (t - s))) ∧ B.mat (B.symKer s t) = B.mat (B.symHeat s) * Matrix.circulant q) ∧
    (∃ q : B.Fld, ∑ x, |q x| ≤ B.Ξ ^ C ∧ B.mat (B.symCov s t) = B.mat (B.symHeat s) * Matrix.circulant q) ∧
    (∑ x, B.fKer t x = 0 ∧ ∑ x, B.kKer t x = 0 ∧ ∑ x, B.op (B.symF t * B.symU s t) x = 0 ∧ ∑ x, B.op (B.symKer s t) x = 0 ∧ ∑ x, B.op (B.symCov s t) x = 0) ∧
    (Real.log (2 * B.Ξ) < |t - s| → B.mat (B.symF t) * B.mat (B.symF s) = 0)

/-- **The operators on slowly varying functions** (e.lower.smooth, line 8855, a display after Lemma 20.5). Paper: "`|f_t v| + |k_t v| ≤ Ξ^C r_t |∇v|`, `|f_t 𝒰⁰_{s,t} v| ≤ Ξ^C e^{-α(t-s)} min(|v|, r_s|∇v|)`", for `0 ≤ s ≤ t ≤ K-1`, with the `ℓ²`
norms. The minimum is written as two bounds, and norms as square roots. -/
def LowerSmoothing.Stmt : Prop :=
  ForLowerLengths fun C B => ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ v : B.Fld,
    √(sqNorm (B.mat (B.symF t) *ᵥ v)) + √(sqNorm (B.mat (B.symk t) *ᵥ v)) ≤ B.Ξ ^ C * B.len t * √(B.sqGrad v) ∧
    √(sqNorm (B.mat (B.symF t * B.symU s t) *ᵥ v)) ≤ B.Ξ ^ C * Real.exp (-(B.α * (t - s))) * √(sqNorm v) ∧
    √(sqNorm (B.mat (B.symF t * B.symU s t) *ᵥ v)) ≤ B.Ξ ^ C * Real.exp (-(B.α * (t - s))) * (B.len s * √(B.sqGrad v))

/-- **The size of `u_t` and of the square** (e.lower.usize, line 8860, a display after Lemma 20.5). Paper: "`|u_t(x)| ≤ Ξ^C r_t^{-(3-α)/2} ρ_t(x)`, `σ_t ≤ Ξ^C ε r_t^{3-α}`, `σ_t u_t(x)² ≤ Ξ^C ε ρ_t(x)²`."

Form. For every value `k` of the observation `h_t`, `0 ≤ t ≤ K-1`. `0 ≤ σ_t` is asserted (`g_* > 0`); `g_* = O(ε)` is the asymptotic formula of line 8656. -/
def LowerSquareSize.Stmt : Prop :=
  ForLowerLengths fun C B => ∀ t ∈ Set.Icc 0 B.last,
    0 ≤ B.σ t ∧ B.σ t ≤ B.Ξ ^ C * B.ε * B.len t ^ (3 - B.α) ∧
    ∀ (k : B.Fld) (x : TorusSite B.N), |B.u t k x| ≤ B.Ξ ^ C * B.len t ^ (-((3 - B.α) / 2)) * B.ρ t k x ∧ B.σ t * B.u t k x ^ 2 ≤ B.Ξ ^ C * B.ε * B.ρ t k x ^ 2

/-- In the setting of Section 20 the statements on the operators apply, if `R_* ≥ 1` and `ε_* ≤ 1`. -/
theorem LowerBlock.Setting.lengths {B : LowerBlock} {S : StaticConstants} {G : GoodTorusConstants} {εstar R : ℝ} (h : B.Setting S G εstar R) (hS : 1 ≤ S.Rstar)
    (hε : εstar ≤ 1) : 1 ≤ B.len B.last ∧ B.r₀ ≤ B.N := by
  have h1 : 1 ≤ B.len B.last := hS.trans ((le_lateLength B.g (zero_le_one.trans hS) h.ε_pos (h.ε_lt.le.trans hε)).trans h.late)
  have h0 : 0 < B.r₀ := by
    have := one_pos.trans_le h1
    exact pos_of_mul_pos_left this (Real.exp_pos _).le
  refine ⟨h1, le_trans ?_ (h.le_R.trans h.good.le_side)⟩
  have : 1 ≤ Real.exp (- -1) := Real.one_le_exp (by norm_num)
  exact le_mul_of_one_le_right h0.le this

end Phi44Eps
