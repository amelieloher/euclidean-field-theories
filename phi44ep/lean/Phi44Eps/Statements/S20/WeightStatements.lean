module

public import Phi44Eps.Statements.S20.KernelStatements

/-!
# Section 20: facts at one length, and Lemma 20.6 (paper, lines 8787–8812, 8866–8899)

`theta t k` is the random matrix `Θ_t` as a function of `h_t = k`, `thetaFree t` the matrix `Θ_t⁰` (e.lower.Theta). Statements on one observation hold for every value `k`: the constants of a good torus do not depend on the source.

`B.HasInput C₁ F 𝒩` is the standing hypothesis of line 8785: "From now on `F` is admissible with the bound `𝒩`, and `Ξ^{C₂} ε² ≤ 1`", for some `C₂`. In a statement with this hypothesis the constants do not depend on `C₂`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

namespace LowerBlock

variable (B : LowerBlock)

/-- `Θ_t = d_t (G_t - G_t(h_t))` as a function of `h_t = k` (e.lower.Theta, line 8800); `G_t` is the covariance of the torus at the length `r_t` and zero source. -/
noncomputable def theta (t : ℝ) (k : B.Fld) : B.Mat :=
  fun x y => B.d t * (fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y - fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) k) x y)

/-- `Θ_t⁰ = d_t (G_t⁰ - G_t)` (e.lower.Theta, line 8800). -/
noncomputable def thetaFree (t : ℝ) : B.Mat :=
  fun x y => B.d t * (B.mat (B.symG t) x y - fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y)

/-- The standing hypothesis on `F` (line 8785): `F` is a function of `h_{-1}`, admissible with the bound `𝒩` and with a constant `C₂` such that `Ξ^{C₂} ε² ≤ 1`. -/
def HasInput (C₁ : ℝ) (F : B.Fld → ℝ) (𝒩 : ℝ) : Prop := ∃ C₂ : ℝ, B.Ξ ^ C₂ * B.ε ^ 2 ≤ 1 ∧ B.IsAdmissible C₁ C₂ (-1) F 𝒩

/-- `Θ_t + Θ_t⁰ = d_t (G_t⁰ - G_t(h_t))` (line 8798). -/
theorem theta_add_thetaFree (t : ℝ) (k : B.Fld) (x y : TorusSite B.N) :
    (B.theta t k + B.thetaFree t) x y = B.d t * (B.mat (B.symG t) x y - fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) k) x y) := by
  simp only [Matrix.add_apply, theta, thetaFree]
  ring

end LowerBlock

/-! ### Facts at one length -/

/-- **The weight varies slowly** (e.lower.move, line 8792, from e.src.shift). Paper: "`ρ_t(x) ≤ ρ_t(y) (1 + |x-y|/r_t)`." For every torus, every length `r > 0` and every function `k`. It is the triangle inequality for the periodic distance. -/
def WeightMove.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε r : ℝ), 0 < r → ∀ (k : TorusField N) (x y : TorusSite N),
    1 + torusSourceAmplitude N ε r x k ≤ (1 + torusSourceAmplitude N ε r y k) * (1 + torusNorm (x - y) / r)

/-- **The size of the weight** (e.lower.size, line 8794, from Lemma 9.9). Paper: "for `s ≤ t` and `m ≥ 1`, `E[ρ_t(x)^m | h_s] ≤ C_m (1 + e^{-(3-α)(t-s)/2} ρ_s(x))^m`, `E[ρ_t(x)^m] ≤ C_m`."

Form. The first bound is for every value `h_s = k`, with the literal law `stepLaw s t k`; it is also the bound given `𝓕_s`. All levels `-1 ≤ s ≤ t ≤ K-1`. The constant `C` depends on `m`; the bound `ε_*` may depend on `m` too, and only finitely many
`m` are used. Integrability is asserted. The constant `C₁` of Proposition 20.4 depends only on these constants (line 8785). -/
def WeightSize.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ m : ℕ, ForLowerBlocks S G fun C B => ∀ t : ℝ, -1 ≤ t → t ≤ B.last → ∀ x : TorusSite B.N,
    (∀ s : ℝ, -1 ≤ s → s ≤ t → ∀ k : B.Fld, Integrable (fun k' => B.ρ t k' x ^ m) (B.stepLaw s t k) ∧
      ∫ k', B.ρ t k' x ^ m ∂B.stepLaw s t k ≤ C * (1 + Real.exp (-((3 - B.α) * (t - s) / 2)) * B.ρ s k x) ^ m) ∧
    Integrable (fun k => B.ρ t k x ^ m) (B.obsLaw t) ∧ ∫ k, B.ρ t k x ^ m ∂B.obsLaw t ≤ C

/-- **The covariance given the observation** (e.lower.Thetasum, line 8805, and the sentence before it). Paper: "The random matrix `Θ_t` lies entrywise between `0` and `d_t G_t` … `∑_y (1+|x-y|/r_t)^{60} d_t G_t(x,y) ≤ C`,
`∑_y (1+|x-y|/r_t)^{60} Θ_t(x,y) ≤ C ε ρ_t(x)⁸`."

Form. For every value `k` of `h_t`; so it "holds with `τ h_t` in place of `h_t`" (line 8979). -/
def ThetaBounds.Stmt : Prop :=
  ForLowerConstants fun S G => ForLowerBlocks S G fun C B => ∀ t ∈ Set.Icc (-1) B.last, ∀ (k : B.Fld) (x : TorusSite B.N),
    (∀ y, 0 ≤ B.theta t k x y ∧ B.theta t k x y ≤ B.d t * fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y) ∧
    ∑ y, (1 + torusNorm (x - y) / B.len t) ^ 60 * (B.d t * fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x y) ≤ C ∧
    ∑ y, (1 + torusNorm (x - y) / B.len t) ^ 60 * B.theta t k x y ≤ C * B.ε * B.ρ t k x ^ 8

/-- **The deterministic difference** (e.lower.Thetazero, line 8810, from Proposition 8.4, e.Rg and e.vol.zero). Paper: "The kernel `Θ_t⁰` is deterministic … `|(e^{r_t²Δ} Θ_t⁰)(x)| ≤ C ε r_t⁻³ (1+|x|/r_t)^{-100}`." -/
def ThetaFreeBound.Stmt : Prop :=
  ForLowerConstants fun S G => ForLowerBlocks S G fun C B => ∀ t ∈ Set.Icc (-1) B.last, ∀ x y : TorusSite B.N,
    |(B.mat (B.symHeat t) * B.thetaFree t) x y| ≤ C * B.ε * B.len t ^ (-3 : ℝ) / (1 + torusNorm (x - y) / B.len t) ^ 100

/-! ### Lemma 20.6 -/

/-- **Lemma 20.6(i), Weights** (`l.lower.weights`, e.lower.weights, line 8871). Paper: "Let `m ≥ 0` and `t₁,…,t_i ∈ [0,K-1]`. With an exponent `C` that depends on `i` and `m`,
`E[∑ₓ w̄(x)² ρ_{t₁}(x)^m ⋯ ρ_{t_i}(x)^m] ≤ Ξ^C 𝒩`."

Form. For every chain without cutoff, since the mean contains several observations. `m` is a natural number (a larger `m` gives a larger left side, as `ρ ≥ 1`). `i = 0` is allowed: `E[|w̄|²] ≤ Ξ^C 𝒩`. Integrability is asserted. -/
def LowerWeights.partTruncated.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ (C₁ : ℝ) (i m : ℕ), ForLowerBlocks S G fun C B => ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.HasInput C₁ F 𝒩 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
    ∀ τ : Fin i → ℝ, (∀ j, τ j ∈ Set.Icc 0 B.last) →
      Integrable (fun ω => ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * ∏ j, B.ρ (τ j) (B.path H ω (τ j)) x ^ m) P ∧
      ∫ ω, ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * ∏ j, B.ρ (τ j) (B.path H ω (τ j)) x ^ m ∂P ≤ B.Ξ ^ C * 𝒩

/-- **Lemma 20.6(ii), Weights** (`l.lower.weights`, e.lower.transfer, line 8876). Paper: "Let `s' ≤ s` and `0 ≤ m ≤ 40`, let `k ≥ 0` be a kernel with `∑_z k(z)(1+|z|/r_s)^{60} ≤ 1`, and let `a : 𝕋_n → [0,∞)` be random. Then
`b(y) := ∑ₓ a(x)(kΘ_s)(x,y)` satisfies `∑_y b(y)² ρ_{s'}(y)^m ≤ C ε² ∑ₓ a(x)² ρ_s(x)^{16} ρ_{s'}(x)^m`."

Form. The lemma is pointwise in the randomness, so it is stated for all values `h_s = k`, `h_{s'} = k'` and all functions `a ≥ 0`. The kernel is `q`; the levels are `-1 ≤ s' ≤ s ≤ K-1`. -/
def LowerWeights.partTransfer.Stmt : Prop :=
  ForLowerConstants fun S G => ForLowerBlocks S G fun C B => ∀ s' s : ℝ, -1 ≤ s' → s' ≤ s → s ≤ B.last → ∀ m : ℕ, m ≤ 40 →
    ∀ q : B.Fld, (∀ z, 0 ≤ q z) → ∑ z, q z * (1 + torusNorm z / B.len s) ^ 60 ≤ 1 → ∀ (a k k' : B.Fld), (∀ x, 0 ≤ a x) →
      ∑ y, (∑ x, a x * (Matrix.circulant q * B.theta s k) x y) ^ 2 * B.ρ s' k' y ^ m ≤
        C * B.ε ^ 2 * ∑ x, a x ^ 2 * B.ρ s k x ^ 16 * B.ρ s' k' x ^ m

/-- **The transfer of the weights through `𝒦_{s,t}`** (e.lower.transferK, line 8897, a display after Lemma 20.6). Paper: "for the function `b(y) := ∑ₓ a(x) |𝒦_{s,t}(Θ_s+Θ_s⁰)|(x,y)`,
`∑_y b(y)² ρ_{s'}(y)^m ≤ Ξ^C ε² e^{-2α(t-s)} ∑ₓ a(x)² ρ_s(x)^{16} ρ_{s'}(x)^m`, `s' ≤ s ≤ t`."

Form. As in Lemma 20.6(ii), for `0 ≤ m ≤ 40`, all values `h_s = k`, `h_{s'} = k'` and all `a ≥ 0`. The absolute value is that of the entries of the product. The levels are `-1 ≤ s' ≤ s`, `0 ≤ s ≤ t ≤ K-1`. -/
def LowerTransfer.Stmt : Prop :=
  ForLowerConstants fun S G => ForLowerBlocks S G fun C B => ∀ s' s t : ℝ, -1 ≤ s' → s' ≤ s → 0 ≤ s → s ≤ t → t ≤ B.last → ∀ m : ℕ, m ≤ 40 →
    ∀ (a k k' : B.Fld), (∀ x, 0 ≤ a x) →
      ∑ y, (∑ x, a x * |(B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) x y|) ^ 2 * B.ρ s' k' y ^ m ≤
        B.Ξ ^ C * B.ε ^ 2 * Real.exp (-(2 * B.α * (t - s))) * ∑ x, a x ^ 2 * B.ρ s k x ^ 16 * B.ρ s' k' x ^ m

end Phi44Eps
