module

public import Phi44Eps.Defs.S20.Operators
public import Phi44Eps.Defs.S15.Good
public import Phi44Eps.Defs.S7.Constants
public import Phi44Eps.Defs.P1b.DynamicExponentDefs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Section 20: the trial function of a block, admissible functions, and the order of the constants (paper, lines 8656–8756, 8785)

**Observations.** The observations belong to the base `(∞,0)`: `h_t = D_t φ + ζ_t` (line 8660). `B.IsChain φ H P` is this chain, with `H r` the observation at the length `r`; `B.path H ω` is the path `t ↦ h_t` with the *level* as
index. `B.IsChainFrom s k φ H P` is the chain that belongs to the base `(r_s, k)`: by Lemma 9.7(i) it is the law of the chain given `𝓕_s`, on the event `h_s = k`. `B.obsLaw t` is the law of `h_t`, and `B.stepLaw s t k` the law of `h_t`
given `h_s = k`, `s ≤ t`; both are literal measures of `S9/Chain`.

**Means given a finer observation.** For `s ≤ t` (e.lower.chain, line 8681) `h_s = D_s D_t⁻¹ h_t + ζ'_s`, where `ζ'_s` is independent of `φ` and of all `h_u` with `u ≥ t` and has the covariance `D_s - D_s D_t⁻¹ D_s`. So
`E[f(h_s) | h_t = k]` is the literal Gaussian integral `B.back s t f k` (`coarseMean`). Hence `w`, `w̄` and `F⁺`, which the paper defines as conditional means, are literal functions here:
* `w`, `w̄` (e.lower.w) are functions of `h_0`, `ψ̄` (line 8719) is a function of `h_0` through `stepLaw`;
* `F⁺` (e.lower.Fplus): `E[F | h_{K-1}]` is `back (-1) (K-1) F`; since `h_0` and `h_{K-1}` are independent given `h_t`, `E[w̄(x) u_t(x)³ | h_{K-1}] = back t (K-1) (back 0 t w̄(x) · u_t(x)³)`; and `E[w̄(x) ψ̄(x) | h_{K-1}] = back 0 (K-1) (w̄(x) ψ̄(x))`.
That these functions are the conditional expectations of the paper is `BlockIdentity.Stmt` in `S20/ChainStatements`.

**The gradient.** "`∂` is the gradient in the field at fixed noise … so `∂Φ = D_t Φ'` if `Φ` is a function of `h_t` with the gradient `Φ'`" (line 8660). So `∂_y Φ` is the derivative of `Φ` in the direction `D_t δ_y` (`obsGradient`).

**Regularity.** "All functions that we differentiate are locally Lipschitz and, with their derivatives, of polynomial growth" (line 8660). `PolyLipschitz` is this class. The function `F` of a block is differentiated twice (`w̃ = v₀ + ∂F`
is differentiated in e.lower.H3), so `F` and its first derivatives have to be in the class: `IsTrialFunction`.

**Constants.** `ForLowerConstants`, `ForLowerBlocks` and `ForLargeLowerBlocks` are the order in which the constants are chosen, once for all statements.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

/-! ### Regularity, gradients, means given a finer observation -/

/-- `F` is locally Lipschitz and it grows, with its derivatives, at most polynomially (line 8660): `|F(φ) - F(ψ)| ≤ C (1 + ‖φ‖ + ‖ψ‖)^m ‖φ - ψ‖`. -/
def PolyLipschitz {X : Type*} [Fintype X] (F : (X → ℝ) → ℝ) : Prop :=
  ∃ (C : ℝ) (m : ℕ), ∀ φ ψ : X → ℝ, |F φ - F ψ| ≤ C * (1 + ‖φ‖ + ‖ψ‖) ^ m * ‖φ - ψ‖

/-- `F` is differentiable, and `F` and its partial derivatives are in the class `PolyLipschitz`. -/
structure IsTrialFunction {X : Type*} [Fintype X] [DecidableEq X] (F : (X → ℝ) → ℝ) : Prop where
  differentiable : Differentiable ℝ F
  polyLipschitz : PolyLipschitz F
  gradient : ∀ y, PolyLipschitz fun k => spinGradient F k y

section General

variable (N : ℕ) [NeZero N] (ε : ℝ)

/-- The function `D_r δ_y` on the torus, `z ↦ D_r(z - y)`: the change of the observation `h_r` if the field changes by `δ_y` at fixed noise. -/
def cutColumn (r : ℝ) (y : TorusSite N) : TorusField N := fun z => torusCutKernel N ε r (z - y)

/-- `∂_y Φ` for a function `Φ = G(h_r)` of the observation `h_r = k`: the derivative in the field at fixed noise (line 8660), `(D_r G')(y)`. -/
def obsGradient (r : ℝ) (G : TorusField N → ℝ) (k : TorusField N) (y : TorusSite N) : ℝ := lineDeriv ℝ G k (cutColumn N ε r y)

/-- `E[f(h_u) | h_r = k]` for `0 < r ≤ u` (e.lower.chain, line 8681), a Gaussian integral: `h_u = D_u D_r⁻¹ h_r + ζ'_u`, and `ζ'_u` has the covariance `D_u - D_u D_r⁻¹ D_u`. -/
def coarseMean (r u : ℝ) (f : TorusField N → ℝ) (k : TorusField N) : ℝ :=
  ∫ z, f ((torusWindowMatrix N ε u ⊤ * (torusWindowMatrix N ε r ⊤)⁻¹) *ᵥ k + z)
    ∂centredGaussian (torusWindowMatrix N ε u ⊤ - torusWindowMatrix N ε u ⊤ * (torusWindowMatrix N ε r ⊤)⁻¹ * torusWindowMatrix N ε u ⊤)

end General

namespace LowerBlock

variable (B : LowerBlock)

/-! ### The chain in levels -/

/-- The path `t ↦ h_t` of the observations, with the level `t` as index. -/
def path {Ω : Type*} (H : ℝ → Ω → B.Fld) (ω : Ω) (t : ℝ) : B.Fld := H (B.len t) ω

/-- The field and the observations `h_t = D_t φ + ζ_t` of the torus of the block without cutoff (line 8660). -/
abbrev IsChain {Ω : Type*} [MeasurableSpace Ω] (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld) (P : Measure Ω) : Prop := IsTorusChain B.N B.ε B.g B.lam ⊤ 0 φ H P

/-- The field and the observations that belong to `(r_s, k)`: the chain given `𝓕_s` where `h_s = k` (line 8901). -/
abbrev IsChainFrom {Ω : Type*} [MeasurableSpace Ω] (s : ℝ) (k : B.Fld) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld) (P : Measure Ω) : Prop :=
  IsTorusChain B.N B.ε B.g B.lam (.ofReal (B.len s)) k φ H P

/-- The law of the observation `h_t`. -/
def obsLaw (t : ℝ) : Measure B.Fld := torusObsLaw B.N B.ε B.g B.lam (B.len t) ⊤ 0

/-- The law of `h_t` given `h_s = k`, for `s ≤ t`. For `s = t` it is the unit mass at `k`. -/
def stepLaw (s t : ℝ) (k : B.Fld) : Measure B.Fld := torusObsLaw B.N B.ε B.g B.lam (B.len t) (.ofReal (B.len s)) k

/-- `E[f(h_s) | h_t = k]` for `s ≤ t`. -/
def back (s t : ℝ) (f : B.Fld → ℝ) (k : B.Fld) : ℝ := coarseMean B.N B.ε (B.len t) (B.len s) f k

/-- `∂_y Φ` at `h_t = k` for a function `Φ = G(h_t)`. -/
def grad (t : ℝ) (G : B.Fld → ℝ) (k : B.Fld) (y : TorusSite B.N) : ℝ := obsGradient B.N B.ε (B.len t) G k y

/-! ### The functions of a block -/

/-- `w̃ = v₀ + ∂F` for a function `F` of `h_t` (e.lower.w, line 8716, with `t = -1`). -/
def tilde (t : ℝ) (F : B.Fld → ℝ) (k : B.Fld) : B.Fld := fun x => zeroWave B.N x + B.grad t F k x

/-- `w = E[w̃ | h_0]` as a function of `h_0 = k`, for a function `F` of `h_{-1}` (e.lower.w, line 8716). -/
def w (F : B.Fld → ℝ) (k : B.Fld) : B.Fld := fun x => B.back (-1) 0 (fun k' => B.tilde (-1) F k' x) k

/-- `w̄(x) = E[ϑ(ρ_{-1}(x)/Ξ) w̃(x) | h_0]` as a function of `h_0 = k` (e.lower.w, line 8716). -/
def wbar (F : B.Fld → ℝ) (k : B.Fld) : B.Fld := fun x => B.back (-1) 0 (fun k' => bump (B.ρ (-1) k' x / B.Ξ) * B.tilde (-1) F k' x) k

/-- `ψ(x) = -⅓ ∫₀^{K-1} σ_t u_t(x)³ dt` (e.lower.psi, line 8710), a function of the path `p : t ↦ h_t`. -/
def psi (p : ℝ → B.Fld) (x : TorusSite B.N) : ℝ := -(1 / 3) * ∫ t in (0 : ℝ)..B.last, B.σ t * B.u t (p t) x ^ 3

/-- `ψ̄(x) = E[ψ(x) | h_0]` as a function of `h_0 = k` (line 8719). -/
def psiBar (k : B.Fld) (x : TorusSite B.N) : ℝ := -(1 / 3) * ∫ t in (0 : ℝ)..B.last, B.σ t * ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k

/-- The function that is added to `F` in a block, `∑ₓ w̄(x) (ψ(x) - ψ̄(x))` (e.lower.Fplus), a function of the path. -/
def added (F : B.Fld → ℝ) (p : ℝ → B.Fld) : ℝ := ∑ x, B.wbar F (p 0) x * (B.psi p x - B.psiBar (p 0) x)

/-- `F⁺ = E[F + ∑ₓ w̄(x)(ψ(x) - ψ̄(x)) | h_{K-1}]` as a function of `h_{K-1} = k` (e.lower.Fplus, line 8721); see the module docstring for the three terms. -/
def next (F : B.Fld → ℝ) (k : B.Fld) : ℝ :=
  B.back (-1) B.last F k + ∑ x,
    (-(1 / 3) * (∫ t in (0 : ℝ)..B.last, B.σ t * B.back t B.last (fun k' => B.back 0 t (fun k'' => B.wbar F k'' x) k' * B.u t k' x ^ 3) k) -
      B.back 0 B.last (fun k' => B.wbar F k' x * B.psiBar k' x) k)

/-- `∂_y ψ(x) = -∫₀^{K-1} σ_t u_t(x)² k_t(x-y) dt` (e.lower.k with e.lower.psi). -/
def gradPsi (p : ℝ → B.Fld) (x y : TorusSite B.N) : ℝ := -∫ t in (0 : ℝ)..B.last, B.σ t * B.u t (p t) x ^ 2 * B.kKer t (x - y)

/-- `𝒴 = ∑ₓ w̄(x) ∂ψ(x)` (e.lower.terms, line 8733), a function of the path. -/
def termY (F : B.Fld → ℝ) (p : ℝ → B.Fld) : B.Fld := fun y => ∑ x, B.wbar F (p 0) x * B.gradPsi p x y

/-- `ℳ = ∑ₓ w̄(x) ∂ψ̄(x)` (e.lower.terms, line 8733), a function of `h_0 = k`. -/
def termM (F : B.Fld → ℝ) (k : B.Fld) : B.Fld := fun y => ∑ x, B.wbar F k x * B.grad 0 (fun k' => B.psiBar k' x) k y

/-- `ℛ = ∑ₓ (ψ(x) - ψ̄(x)) ∂w̄(x)` (e.lower.terms, line 8733), a function of the path. -/
def termR (F : B.Fld → ℝ) (p : ℝ → B.Fld) : B.Fld := fun y => ∑ x, (B.psi p x - B.psiBar (p 0) x) * B.grad 0 (fun k' => B.wbar F k' x) (p 0) y

/-- `𝒲 = w + 𝒴 - ℳ + ℛ` (e.lower.identity, line 8728), a function of the path. -/
def termW (F : B.Fld → ℝ) (p : ℝ → B.Fld) : B.Fld := B.w F (p 0) + B.termY F p - B.termM F (p 0) + B.termR F p

/-! ### Admissible functions -/

/-- **Definition 20.3, Admissible functions** (`d.lower.good`, line 8740). Paper: "A function `F` of `h_{-1}` is *admissible* with the bound `𝒩 > 0` if `w̃ = v₀ + ∂F` satisfies
`E[|w̃|²] ≤ 𝒩`, `E[∑ₓ ρ_{-1}(x) w̃(x)²] ≤ C₁ 𝒩`, `r₀² E[|∇w̃|²] ≤ Ξ^{C₂} ε² 𝒩`, `E[∑_{x,y} (1 + |x-y|/r_{-1}) (∂_y w̃(x))²] ≤ d_{-1} 𝒩`. A function of `h_{K-1}` is admissible if it has these properties with `K-1` and `K` in place of `-1` and `0`."

Form. One definition for a function of `h_t` at any level `t`; the paper has `t = -1` and `t = K - 1`, and the length in the third bound is `r_{t+1}`. The constants `C₁`, `C₂` are arguments; they are fixed in `LowerBlockStep.Stmt`. The means
are integrals over the law of `h_t`. The class of functions of line 8660 is a field; by it all means here are finite. -/
structure IsAdmissible (C₁ C₂ t : ℝ) (F : B.Fld → ℝ) (𝒩 : ℝ) : Prop where
  trial : IsTrialFunction F
  pos : 0 < 𝒩
  /-- (e.lower.H1), first bound. -/
  energy : ∫ k, sqNorm (B.tilde t F k) ∂B.obsLaw t ≤ 𝒩
  /-- (e.lower.H1), second bound. -/
  weighted : ∫ k, ∑ x, B.ρ t k x * B.tilde t F k x ^ 2 ∂B.obsLaw t ≤ C₁ * 𝒩
  /-- (e.lower.H3), first bound. -/
  slow : B.len (t + 1) ^ 2 * ∫ k, B.sqGrad (B.tilde t F k) ∂B.obsLaw t ≤ B.Ξ ^ C₂ * B.ε ^ 2 * 𝒩
  /-- (e.lower.H3), second bound. -/
  spread : ∫ k, ∑ x, ∑ y, (1 + torusNorm (x - y) / B.len t) * B.grad t (fun k' => B.tilde t F k' x) k y ^ 2 ∂B.obsLaw t ≤ B.d t * 𝒩

/-- `𝒩⁺ = (1 - γ₂ ε² K + ε^{2+c} K) 𝒩` (e.lower.Nplus, line 8758). -/
def nextBound (c 𝒩 : ℝ) : ℝ := (1 - gammaTwo * B.ε ^ 2 * B.K + B.ε ^ (2 + c) * B.K) * 𝒩

/-- The next block: `r_{-1}` of the next block is `r_{K-1}` of this one (line 8767: "`F_{j+1} := F_j⁺` in the block with `r_{-1} = R e^{-jK}`"). -/
abbrev nextBlock : LowerBlock := { B with r₀ := B.len B.K }

/-! ### The conditions on a block -/

/-- **The setting of Section 20** (lines 8656, 8756). `G` are the constants of Definition 15.2, `S` the constants `C_w, δ, g_w, R_*` of the paper. `0 < ε < ε_*`, `0 < g < ∞` (`0 < g` is part of `good`), the torus is good up to `R`, and
`R_g ≤ r_{K-1} < r_{-1} ≤ R`. The side of the torus is at least `R`, by the definition of a good torus. -/
structure Setting (S : StaticConstants) (G : GoodTorusConstants) (εstar R : ℝ) : Prop where
  ε_pos : 0 < B.ε
  ε_lt : B.ε < εstar
  g_lt_top : B.g < ⊤
  good : IsGoodUpTo G S.Rstar B.ε B.g B.lam B.N R
  late : lateLength S.Rstar B.ε B.g ≤ B.len B.last
  le_R : B.len (-1) ≤ R

end LowerBlock

/-! ### The order of the constants -/

/-- The constants of the whole paper, in their order: `C_w`, the constants `G` of good tori (Theorem 15.3), `δ`, `g_w`, `R_*`. The constants of Section 20 are chosen after them. Statements of this section contain neither `R_*` nor `G` in their
conclusions, and Theorems G and H do not mention `R_*`, so constants that depend on these numbers are sufficient. (In the paper `R_*` is one fixed number and all of them are absolute constants.) -/
def ForLowerConstants (P : StaticConstants → GoodTorusConstants → Prop) : Prop :=
  ∀ᶠ Cw in atTop, ∀ G : GoodTorusConstants, ForStaticConstants Cw fun S => P S G

/-- The order of the constants in a lemma of Section 20 (line 8785: "then the other exponents of `Ξ`, then `c_Ξ`, and finally the upper bound for `ε`"): one constant `C`, then `c_Ξ ∈ (0,1)`, then `ε_*`, then the block. So `C` does not depend on
`c_Ξ`, `ε`, `g`, the lengths or the torus.
* The same `C` is the exponent in `Ξ^C` and the constant `C` in other bounds. This is no restriction: `Ξ ≥ 1`, and all bounds are monotone in `C`. A factor `C` in front of `Ξ^C` is absorbed by the exponent, since `Ξ ≥ 2` for `ε ≤ ε_*(c_Ξ)`.
* A small constant `c > 0` is written `C⁻¹`. -/
def ForLowerBlocks (S : StaticConstants) (G : GoodTorusConstants) (P : ℝ → LowerBlock → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ cΞ ∈ Set.Ioo (0 : ℝ) 1, ∃ εstar : ℝ, 0 < εstar ∧ ∀ (B : LowerBlock) (R : ℝ), B.cΞ = cΞ → B.Setting S G εstar R → P C B

/-- `ForLowerBlocks` for a torus "whose side is sufficiently large, depending on `ε`, `g` and `R`" (line 8756). The number `n₀` does not depend on `r₀` or `λ`: the proof of Proposition 20.1 uses all blocks between `R_g` and `R` on one torus. -/
def ForLargeLowerBlocks (S : StaticConstants) (G : GoodTorusConstants) (P : ℝ → LowerBlock → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ cΞ ∈ Set.Ioo (0 : ℝ) 1, ∃ εstar : ℝ, 0 < εstar ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (R : ℝ), ∃ n₀ : ℕ, ∀ B : LowerBlock,
    B.ε = ε → B.g = g → B.cΞ = cΞ → n₀ ≤ B.N → B.Setting S G εstar R → P C B

/-! ### Checks -/

theorem ForLowerBlocks.toLarge {S : StaticConstants} {G : GoodTorusConstants} {P : ℝ → LowerBlock → Prop} (h : ForLowerBlocks S G P) : ForLargeLowerBlocks S G P := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun c hc => ?_⟩
  obtain ⟨e, he, h⟩ := h c hc
  exact ⟨e, he, fun _ _ R => ⟨0, fun B _ _ hB _ hS => h B R hB hS⟩⟩

theorem LowerBlock.Setting.mono {B : LowerBlock} {S : StaticConstants} {G : GoodTorusConstants} {ε₁ ε₂ R : ℝ} (h : B.Setting S G ε₁ R) (hε : ε₁ ≤ ε₂) :
    B.Setting S G ε₂ R := ⟨h.ε_pos, h.ε_lt.trans_le hε, h.g_lt_top, h.good, h.late, h.le_R⟩

/-- Two statements hold with the same constants, if both are monotone in `C`. -/
theorem ForLowerBlocks.and {S : StaticConstants} {G : GoodTorusConstants} {P Q : ℝ → LowerBlock → Prop} (hP : ForLowerBlocks S G P) (hQ : ForLowerBlocks S G Q)
    (mP : ∀ C C' B, C ≤ C' → P C B → P C' B) (mQ : ∀ C C' B, C ≤ C' → Q C B → Q C' B) : ForLowerBlocks S G fun C B => P C B ∧ Q C B := by
  obtain ⟨C, hC, h⟩ := hP
  obtain ⟨C', _, h'⟩ := hQ
  refine ⟨max C C', lt_max_of_lt_left hC, fun c hc => ?_⟩
  obtain ⟨e, he, h⟩ := h c hc
  obtain ⟨e', he', h'⟩ := h' c hc
  exact ⟨min e e', lt_min he he', fun B R hB hS => ⟨mP _ _ _ (le_max_left _ _) (h B R hB (hS.mono (min_le_left _ _))),
    mQ _ _ _ (le_max_right _ _) (h' B R hB (hS.mono (min_le_right _ _)))⟩⟩

namespace LowerBlock

variable (B : LowerBlock)

theorem nextBlock_len (t : ℝ) : B.nextBlock.len t = B.len (B.K + t) := (B.len_add B.K t).symm

/-- `F⁺`, a function of `h_{K-1}` in this block, is admissible at the level `K - 1` if and only if it is admissible at the level `-1` of the next block. -/
theorem isAdmissible_nextBlock_iff {C₁ C₂ 𝒩 : ℝ} {F : B.Fld → ℝ} :
    B.nextBlock.IsAdmissible C₁ C₂ (-1) F 𝒩 ↔ B.IsAdmissible C₁ C₂ B.last F 𝒩 := by
  have h1 : B.nextBlock.len (-1) = B.len B.last := by rw [nextBlock_len, last, sub_eq_add_neg]
  have h2 : B.nextBlock.len (-1 + 1) = B.len (B.last + 1) := by rw [nextBlock_len, last]; congr 1; ring
  have hO : B.nextBlock.obsLaw (-1) = B.obsLaw B.last := by
    change torusObsLaw B.N B.ε B.g B.lam (B.nextBlock.len (-1)) ⊤ 0 = _
    rw [h1, obsLaw]
  have hG : ∀ G : B.Fld → ℝ, B.nextBlock.grad (-1) G = B.grad B.last G := fun G => by
    funext k y
    change obsGradient B.N B.ε (B.nextBlock.len (-1)) G k y = obsGradient B.N B.ε (B.len B.last) G k y
    rw [h1]
  have hT : B.nextBlock.tilde (-1) F = B.tilde B.last F := by
    funext k x
    change zeroWave B.N x + B.nextBlock.grad (-1) F k x = zeroWave B.N x + B.grad B.last F k x
    rw [hG]
  have hR : B.nextBlock.ρ (-1) = B.ρ B.last := by
    funext k x
    change 1 + torusSourceAmplitude B.N B.ε (B.nextBlock.len (-1)) x k = 1 + torusSourceAmplitude B.N B.ε (B.len B.last) x k
    rw [h1]
  have hd : B.nextBlock.d (-1) = B.d B.last := by
    change cutMass B.ε (B.nextBlock.len (-1)) = _
    rw [h1, LowerBlock.d]
  constructor
  · rintro ⟨a, b, c, d, e, f⟩
    rw [hO, hT] at c d e f
    rw [hR] at d
    rw [h2] at e
    rw [h1, hd] at f
    refine ⟨a, b, c, d, e, le_of_eq_of_le ?_ f⟩
    simp only [hG]
  · rintro ⟨a, b, c, d, e, f⟩
    refine ⟨a, b, ?_, ?_, ?_, ?_⟩
    · rw [hO, hT]; exact c
    · rw [hO, hT, hR]; exact d
    · rw [hO, hT, h2]; exact e
    · rw [hO, hT, h1, hd]
      refine le_of_eq_of_le ?_ f
      simp only [hG]

/-- For `Φ = ⟨q, h_r⟩` the gradient is `∂_y Φ = ⟨q, D_r δ_y⟩`. -/
theorem obsGradient_linear (N : ℕ) [NeZero N] (ε r : ℝ) (q k : TorusField N) (y : TorusSite N) :
    obsGradient N ε r (fun h => q ⬝ᵥ h) k y = q ⬝ᵥ cutColumn N ε r y := by
  have h : HasLineDerivAt ℝ (fun h : TorusField N => q ⬝ᵥ h) (q ⬝ᵥ cutColumn N ε r y) k (cutColumn N ε r y) := by
    unfold HasLineDerivAt
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (q ⬝ᵥ cutColumn N ε r y)).const_add (q ⬝ᵥ k)
  exact h.lineDeriv

end LowerBlock

end Phi44Eps
