module

public import Phi44Eps.Statements.S20.WeightStatements

/-!
# Section 20: the gradient along the chain, the tangent flow, Lemmas 20.2, 20.7, 20.13 (paper, lines 8664–8736, 8901–8943, 9195–9217)

**Statements given `𝓕_s`.** "Let `𝓕_s` be the σ-field of the observations up to the level `s`" (line 8901). By Lemma 9.7(i) the chain given `𝓕_s` belongs to the base `(r_s, h_s)`. So a bound "given `𝓕_s`" with coefficients that depend on the
observations up to `s` is stated for every chain with the base `(r_s, k)`, for every value `k` of `h_s` and for deterministic coefficients. `ChainDisintegration.Stmt` is the way back to the conditional expectation.

**The tangent flow.** `𝒰_{s,t}` is not defined by a choice: `B.IsTangentFlow p s U` says that `U` solves e.lower.tangent along the path `p : t ↦ h_t`. `TangentFlow.Stmt` says that there is exactly one solution for every continuous path, and that it
is the derivative of the chain in its value at the level `s`, times `d_s/d_t`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Matrix Topology

namespace Phi44Eps

/-! ### Lemma 20.2 -/

/-- A functional `Φ` of the paths `u ↦ h_u`, `u ∈ S`, that is locally Lipschitz in the supremum norm over `S` and grows, with its derivatives, at most polynomially (line 8660). It is tested on continuous paths only. -/
def PathPolyLipschitz {X : Type*} [Fintype X] (S : Set ℝ) (Φ : (ℝ → X → ℝ) → ℝ) : Prop :=
  ∃ (C : ℝ) (m : ℕ), ∀ p q : ℝ → X → ℝ, ContinuousOn p S → ContinuousOn q S → ∀ M D : ℝ, (∀ u ∈ S, ‖p u‖ ≤ M ∧ ‖q u‖ ≤ M ∧ ‖p u - q u‖ ≤ D) →
    |Φ p - Φ q| ≤ C * (1 + M) ^ m * D

/-- `∂_y Φ` for a functional `Φ` of the path `p` of the observations: the derivative in the field at fixed noise (line 8660). If the field changes by `δ_y`, then `h_u` changes by `D_u δ_y` for every `u`. -/
noncomputable def pathGradient (N : ℕ) [NeZero N] (ε : ℝ) (Φ : (ℝ → TorusField N) → ℝ) (p : ℝ → TorusField N) (y : TorusSite N) : ℝ :=
  lineDeriv ℝ Φ p fun u => cutColumn N ε u y

/-- **Lemma 20.2(i), The gradient along the chain** (`l.lower.chain`, line 8664). Paper: "If `Φ` depends only on observations `h_s` with `s ≤ t`, then `∂E[Φ | h_t] = E[∂Φ | h_t]` and `∂E[Φ | φ] = E[∂Φ | φ]`."

Form. In lengths: `r = r_t`, and `Φ` depends on the `h_u` with `r ≤ u ≤ u₁`, for some `u₁` (the functions of the section depend on the levels of finitely many blocks). `Φ` is in the class of line 8660. The conditional mean is a function `G` of
`h_t` in the class `PolyLipschitz`; there is only one such function, because `h_t` has a positive density. Its gradient is the conditional mean of `∂Φ`. The existence of the derivatives (almost surely) and the integrability are asserted. The second
formula is for `g < ∞`, when `φ` has a density; the first holds for the Ising model too. -/
def LowerChain.partGradient.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N), IsTorusChain N ε g lam ⊤ 0 φ H P →
    ∀ r u₁ : ℝ, 0 < r → r ≤ u₁ → ∀ Φ : (ℝ → TorusField N) → ℝ, PathPolyLipschitz (Set.Icc r u₁) Φ →
      let X : Ω → ℝ := fun ω => Φ fun u => H u ω
      let dX : TorusSite N → Ω → ℝ := fun y ω => pathGradient N ε Φ (fun u => H u ω) y
      Integrable X P ∧ (∀ y, Integrable (dX y) P ∧ ∀ᵐ ω ∂P, LineDifferentiableAt ℝ Φ (fun u => H u ω) fun u => cutColumn N ε u y) ∧
      (∃ G : TorusField N → ℝ, PolyLipschitz G ∧ P[X | MeasurableSpace.comap (H r) inferInstance] =ᵐ[P] (fun ω => G (H r ω)) ∧
        ∀ y, P[dX y | MeasurableSpace.comap (H r) inferInstance] =ᵐ[P] fun ω => obsGradient N ε r G (H r ω) y) ∧
      (g < ⊤ → ∃ G : TorusField N → ℝ, PolyLipschitz G ∧ P[X | MeasurableSpace.comap φ inferInstance] =ᵐ[P] (fun ω => G (φ ω)) ∧
        ∀ y, P[dX y | MeasurableSpace.comap φ inferInstance] =ᵐ[P] fun ω => spinGradient G (φ ω) y)

/-- **Lemma 20.2(ii), The gradient along the chain** (`l.lower.chain`, line 8664). Paper: "If `Φ` depends only on `h_{t-1}`, then, even if it is not differentiable, `|∂E[Φ | h_t]|² ≤ C d_t E[Φ² | h_t]` and
`|∇∂E[Φ | h_t]|² ≤ C d_t r_t⁻² E[Φ² | h_t]`."

Form. `Φ = f(h_{t-1})` with a measurable `f` of polynomial growth, `r = r_t` and `r_{t-1} = e r`. The conditional means are the literal functions `coarseMean` of `h_t = k`, and the bounds hold for every `k`. The mean is differentiable (asserted). The
law of the field does not enter. The constant is absolute. -/
def LowerChain.partSmoothing.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ r : ℝ, 0 < r → ∀ f : TorusField N → ℝ, Measurable f →
    (∃ (a : ℝ) (m : ℕ), ∀ k, |f k| ≤ a * (1 + ‖k‖) ^ m) →
      let M : TorusField N → ℝ := coarseMean N ε r (Real.exp 1 * r) f
      Differentiable ℝ M ∧ ∀ k : TorusField N,
        ∑ y, obsGradient N ε r M k y ^ 2 ≤ C * cutMass ε r * coarseMean N ε r (Real.exp 1 * r) (fun k' => f k' ^ 2) k ∧
        ∑ i : Fin 3, ∑ y, torusDiff i (obsGradient N ε r M k) y ^ 2 ≤ C * cutMass ε r * r ^ (-2 : ℝ) * coarseMean N ε r (Real.exp 1 * r) (fun k' => f k' ^ 2) k

/-! ### Conditional means as literal functions -/

/-- **The mean given a finer observation** (e.lower.chain, line 8681, from Lemma 9.7(ii)). Paper: "`h_s = D_s D_t⁻¹ h_t + ζ'_s`, `s ≤ t`, where the Gaussian family `(ζ'_s)_{s ≤ t}` is independent of `φ` and of all `h_u` with `u ≥ t`."

Form. In lengths, `0 < r ≤ u`: for every measurable `f` with `f(h_u)` integrable, `coarseMean N ε r u f (h_r)` is the conditional mean of `f(h_u)` given `φ` and all `h_{r'}` with `r' ≤ r`; hence also given `h_r` alone. The covariance matrix is positive
semidefinite, so that the Gaussian measure in `coarseMean` is the paper's. -/
def CoarseMeanGivenFine.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N), IsTorusChain N ε g lam ⊤ 0 φ H P →
    ∀ r u : ℝ, 0 < r → r ≤ u →
      (torusWindowMatrix N ε r ⊤).PosDef ∧
      (torusWindowMatrix N ε u ⊤ - torusWindowMatrix N ε u ⊤ * (torusWindowMatrix N ε r ⊤)⁻¹ * torusWindowMatrix N ε u ⊤).PosSemidef ∧
      ∀ f : TorusField N → ℝ, Measurable f → Integrable (fun ω => f (H u ω)) P →
        P[fun ω => f (H u ω) | MeasurableSpace.comap (fun ω => (φ ω, obsPath H (Set.Ioc 0 r) ω)) inferInstance] =ᵐ[P] fun ω => coarseMean N ε r u f (H r ω)

/-- **From chains with a fixed base to conditional means** (background, a form of Lemma 9.7(i)). Let `Φ` be a function of the field and of the observations at the lengths up to `r`, and let `m(k)` be its mean for every chain with the base `(r,k)`. Then
`m(h_r)` is the mean of `Φ` given the observations at the lengths `≥ r`, for a chain with any base `(R,h)`. The first clause is the same for functions with values in `[0,∞]`; it gives the integrability. -/
def ChainDisintegration.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : TorusField N), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → IsChainBase R h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N), IsTorusChain N ε g lam R h φ H P →
    ∀ r ∈ chainLengths R,
      (∀ (Φ : TorusField N × (Set.Ioc 0 r → TorusField N) → ℝ≥0∞) (m : TorusField N → ℝ≥0∞), Measurable Φ → Measurable m →
        (∀ (k : TorusField N) (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (φ' : Ω' → TorusField N) (H' : ℝ → Ω' → TorusField N),
          IsTorusChain N ε g lam (.ofReal r) k φ' H' P' → ∫⁻ ω, Φ (φ' ω, obsPath H' (Set.Ioc 0 r) ω) ∂P' = m k) →
        ∫⁻ ω, Φ (φ ω, obsPath H (Set.Ioc 0 r) ω) ∂P = ∫⁻ k, m k ∂torusObsLaw N ε g lam r R h) ∧
      ∀ (Φ : TorusField N × (Set.Ioc 0 r → TorusField N) → ℝ) (m : TorusField N → ℝ), Measurable Φ → Integrable (fun ω => Φ (φ ω, obsPath H (Set.Ioc 0 r) ω)) P →
        (∀ (k : TorusField N) (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (φ' : Ω' → TorusField N) (H' : ℝ → Ω' → TorusField N),
          IsTorusChain N ε g lam (.ofReal r) k φ' H' P' → ∫ ω, Φ (φ' ω, obsPath H' (Set.Ioc 0 r) ω) ∂P' = m k) →
        P[fun ω => Φ (φ ω, obsPath H (Set.Ioc 0 r) ω) | obsSigma H (coarseLengths r R)] =ᵐ[P] fun ω => m (H r ω)

/-- **The function `F⁺` and its gradient** (e.lower.w, e.lower.Fplus, e.lower.identity, lines 8714–8736). Paper: "`w := E[w̃ | h_0]`, `w̄(x) := E[ϑ(ρ_{-1}(x)/Ξ) w̃(x) | h_0]`. With `ψ̄(x) := E[ψ(x) | h_0]` the new function is
`F⁺ := E[F + ∑ₓ w̄(x)(ψ(x) - ψ̄(x)) | h_{K-1}]` … the mean of `w̃` given all `h_t` with `t ≥ 0` is `w`. So … `v₀ + ∂F⁺ = E[𝒲 | h_{K-1}]`, `𝒲 := w + 𝒴 - ℳ + ℛ` … Since `ψ - ψ̄` has mean zero given `h_0`, we have `E[⟨v,ℛ⟩] = 0` for every
function `v` that depends only on `h_0`."

Form. The first five claims say that the literal functions `w`, `wbar`, `psiBar`, `next` of `S20/Trial` are the conditional means of the paper. `F⁺` is again in the class of functions that are differentiated twice. No smallness: `0 < ε ≤ 1/5`, every
mass, `0 < g ≤ ∞`, every length `r₀ > 0`. -/
def BlockIdentity.Stmt : Prop :=
  ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → IsFerroParam B.g (-B.lam) → 0 < B.r₀ → ∀ F : B.Fld → ℝ, IsTrialFunction F →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
      let fine : MeasurableSpace Ω := MeasurableSpace.comap (obsPath H (Set.Ioc 0 (B.len 0))) inferInstance
      let last : MeasurableSpace Ω := MeasurableSpace.comap (H (B.len B.last)) inferInstance
      let h : Ω → ℝ → B.Fld := fun ω => B.path H ω
      (∀ x, P[fun ω => B.tilde (-1) F (h ω (-1)) x | fine] =ᵐ[P] fun ω => B.w F (h ω 0) x) ∧
      (∀ x, P[fun ω => bump (B.ρ (-1) (h ω (-1)) x / B.Ξ) * B.tilde (-1) F (h ω (-1)) x | fine] =ᵐ[P] fun ω => B.wbar F (h ω 0) x) ∧
      (∀ x, Integrable (fun ω => B.psi (h ω) x) P ∧ P[fun ω => B.psi (h ω) x | MeasurableSpace.comap (H (B.len 0)) inferInstance] =ᵐ[P] fun ω => B.psiBar (h ω 0) x) ∧
      (Integrable (fun ω => F (h ω (-1))) P ∧ Integrable (fun ω => B.added F (h ω)) P ∧
        P[fun ω => F (h ω (-1)) + B.added F (h ω) | last] =ᵐ[P] fun ω => B.next F (h ω B.last)) ∧
      IsTrialFunction (B.next F) ∧
      (∀ y, Integrable (fun ω => B.termW F (h ω) y) P ∧ P[fun ω => B.termW F (h ω) y | last] =ᵐ[P] fun ω => B.tilde B.last (B.next F) (h ω B.last) y) ∧
      ∀ v : B.Fld → B.Fld, (∀ y, MemLp (fun k => v k y) 2 (B.obsLaw 0)) →
        Integrable (fun ω => v (h ω 0) ⬝ᵥ B.termR F (h ω)) P ∧ ∫ ω, v (h ω 0) ⬝ᵥ B.termR F (h ω) ∂P = 0

/-! ### The tangent flow -/

/-- `U t = 𝒰_{s,t}`, `t ≥ s`, solves the equation of the tangent flow along the path `p : t ↦ h_t` (e.lower.tangent, line 8908): `∂_t 𝒰_{s,t} v = -α 𝒰_{s,t} v + α e^{r_t²Δ} d_t G_t(h_t) 𝒰_{s,t} v`, `𝒰_{s,s} v = v`, as an integral
equation for the entries. `chainResponse … (r_t) (p t)` is the matrix `α d_t e^{r_t²Δ} G_t(h_t)` of Section 9. -/
structure LowerBlock.IsTangentFlow (B : LowerBlock) (p : ℝ → B.Fld) (s : ℝ) (U : ℝ → B.Mat) : Prop where
  continuousOn : ∀ x y, ContinuousOn (fun t => U t x y) (Set.Ici s)
  eq : ∀ t, s ≤ t → ∀ x y, U t x y = (1 : B.Mat) x y + ∫ τ in s..t, (-B.α • U τ + chainResponse B.N B.ε B.g B.lam (B.len τ) (p τ) * U τ) x y

/-- **The tangent flow** (line 8906, from Lemma 9.8). Paper: "Let `𝒰_{s,t}v` be the derivative of `h_t` in the direction `v` at `h_s`, with `B` fixed, times `d_s/d_t`. Since `G_t` is the derivative of `m_t`," e.lower.tangent.

Form. For every continuous path there is exactly one solution. For the solutions `V k` of the equation of the chain (`IsChainPath`) from the length `r_s`, with the value `k` there and a fixed path `w` of the Brownian motion, the derivative of
`k ↦ V k r_t` at `h` is `(d_t/d_s) 𝒰_{s,t}`, where `𝒰` is the solution along the path of `V h`. -/
def TangentFlow.Stmt : Prop :=
  ∀ B : LowerBlock, 0 ≤ B.ε → B.ε ≤ 1 / 5 → IsFerroParam B.g (-B.lam) → 0 < B.r₀ → ∀ s : ℝ,
    (∀ p : ℝ → B.Fld, ContinuousOn p (Set.Ici s) → ∃ U : ℝ → B.Mat, B.IsTangentFlow p s U ∧ ∀ U', B.IsTangentFlow p s U' → ∀ t, s ≤ t → U' t = U t) ∧
    ∀ w : TorusSite B.N → ℝ≥0 → ℝ, (∀ x, Continuous (w x)) → ∀ V : B.Fld → ℝ → B.Fld, (∀ k, IsChainPath B.N B.ε B.g B.lam (B.len s) w k (V k)) →
      ∀ (h : B.Fld) (U : ℝ → B.Mat), B.IsTangentFlow (fun t => V h (B.len t)) s U → ∀ t, s ≤ t →
        HasFDerivAt (fun k => V k (B.len t)) (Matrix.toLin' ((B.d t / B.d s) • U t)).toContinuousLinearMap h

/-- **Bounds for the tangent flow** (line 8917, a fact without a number; from Lemma 9.8). Paper: "`|(𝒰_{s,t}v)(x)|` is at most the convolution of `|v|` with a nonnegative kernel. Its sum is at most `e^{Cε(t-s)} ≤ C` … its moments of order `m` are at most
`C_m r_s^m`. Hence `|𝒰_{s,t} v| ≤ C|v|`."

Form. The entries of `𝒰_{s,t}` are nonnegative and at most `q(x-y)`, with one kernel `q` for all paths. The sum of `q` and its moment of order `m` are in one bound. For `-1 ≤ s ≤ t ≤ K-1`. -/
def TangentFlowBound.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ m : ℕ, ForLowerBlocks S G fun C B => ∀ s t : ℝ, -1 ≤ s → s ≤ t → t ≤ B.last →
    ∃ q : B.Fld, ∑ x, q x * (1 + torusNorm x / B.len s) ^ m ≤ C ∧
      ∀ p : ℝ → B.Fld, ContinuousOn p (Set.Ici s) → ∀ U : ℝ → B.Mat, B.IsTangentFlow p s U →
        (∀ x y, 0 ≤ U t x y ∧ U t x y ≤ q (x - y)) ∧ ∀ v : B.Fld, √(sqNorm (U t *ᵥ v)) ≤ C * √(sqNorm v)

/-- **Expansion around the free flow** (e.lower.duhamel, line 8921, and its form without `f_t`, line 9051). Paper: "By (e.lower.Theta), (e.lower.U0) and the formula of variation of constants,
`f_t 𝒰_{s,t} v = f_t 𝒰⁰_{s,t} v - α ∫_s^t 𝒦_{s',t}(Θ_{s'} + Θ⁰_{s'}) 𝒰_{s,s'} v ds'`."

Form. An equation of matrices for every continuous path. The second formula is the one that is used "once more, without `f_t`" in the proof of Lemma 20.11. -/
def TangentFlowExpansion.Stmt : Prop :=
  ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → IsFerroParam B.g (-B.lam) → 0 < B.r₀ → ∀ (s : ℝ) (p : ℝ → B.Fld), ContinuousOn p (Set.Ici s) →
    ∀ U : ℝ → B.Mat, B.IsTangentFlow p s U → ∀ t, s ≤ t → ∀ x y,
      (B.mat (B.symF t) * U t) x y = B.mat (B.symF t * B.symU s t) x y - B.α * ∫ τ in s..t, (B.mat (B.symKer τ t) * (B.theta τ (p τ) + B.thetaFree τ) * U τ) x y ∧
      U t x y = B.mat (B.symU s t) x y - B.α * ∫ τ in s..t, (B.mat (B.symU τ t * B.symHeat τ) * (B.theta τ (p τ) + B.thetaFree τ) * U τ) x y

/-- **The push formula** (e.lower.push, line 8913). Paper: "If `φ` is shifted by `v`, then `h_s` is shifted by `D_s v`. So for every function `v` that depends only on `h_s`
`⟨v, ∂E[σ_t u_t(x)³ | h_s]⟩ = 3 E[σ_t u_t(x)² (f_t 𝒰_{s,t} d_s⁻¹ D_s v)(x) | h_s]`."

Form. For every value `k` of `h_s`. The conditional mean is a differentiable function of `k`; its derivative in any direction `q` is given. The left side of the paper is the direction `q = D_s v`, and the proof of Lemma 20.13 uses the direction
`q = e^{r_s²Δ/2} v` ("As in (e.lower.push)", line 9204). `T ω` is the tangent flow along the path of `ω`. -/
def PushFormula.Stmt : Prop :=
  ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → IsFerroParam B.g (-B.lam) → 0 < B.r₀ → ∀ s t : ℝ, s ≤ t → ∀ (k : B.Fld),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom s k φ H P →
    ∀ T : Ω → ℝ → B.Mat, (∀ᵐ ω ∂P, B.IsTangentFlow (B.path H ω) s (T ω)) → ∀ (x : TorusSite B.N) (q : B.Fld),
      let M : B.Fld → ℝ := fun k' => ∫ k'', B.σ t * B.u t k'' x ^ 3 ∂B.stepLaw s t k'
      let Y : Ω → ℝ := fun ω => B.σ t * B.u t (B.path H ω t) x ^ 2 * ((B.mat (B.symF t) * T ω t) *ᵥ ((B.d s)⁻¹ • q)) x
      Differentiable ℝ M ∧ Integrable Y P ∧ fderiv ℝ M k q = 3 * ∫ ω, Y ω ∂P

/-! ### Lemma 20.7 and Lemma 20.13 -/

/-- **Lemma 20.7, Response of the square** (`l.lower.response`, line 8925). Paper: "Let `0 ≤ s ≤ t ≤ K-1`, and let `a` and `v` be functions on the torus that depend only on the observations up to the level `s`. Then
`E[∑ₓ |a(x)| σ_t u_t(x)² |(f_t 𝒰_{s,t} v)(x)| | 𝓕_s] ≤ Ξ^C ε (e^{-α(t-s)} + ε) (∑ₓ a(x)² ρ_s(x)^{20})^{1/2} |v|`."

Form. Given `𝓕_s` the chain belongs to `(r_s, k)` with `k = h_s`, and `a`, `v` are fixed functions (module docstring). `T ω` is the tangent flow along the path. Integrability is asserted. -/
def LowerResponse.Stmt : Prop :=
  ForLowerConstants fun S G => ForLowerBlocks S G fun C B => ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ k a v : B.Fld,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom s k φ H P →
    ∀ T : Ω → ℝ → B.Mat, (∀ᵐ ω ∂P, B.IsTangentFlow (B.path H ω) s (T ω)) →
      let Y : Ω → ℝ := fun ω => ∑ x, |a x| * (B.σ t * B.u t (B.path H ω t) x ^ 2) * |((B.mat (B.symF t) * T ω t) *ᵥ v) x|
      Integrable Y P ∧
      ∫ ω, Y ω ∂P ≤ B.Ξ ^ C * B.ε * (Real.exp (-(B.α * (t - s))) + B.ε) * √(∑ x, a x ^ 2 * B.ρ s k x ^ 20) * √(sqNorm v)

/-- **The martingale of a function of `h_t`** (background for line 9212: "By the inequality of Burkholder, Davis and Gundy, Minkowski's inequality"). Let `f` be a function of `h_t`, and let `M_τ(h_τ) = E[f(h_t) | 𝓕_τ]`, `s ≤ τ ≤ t`. This martingale is driven
by the noise of e.lower.sde, so its quadratic variation grows at the rate `q_τ = |(α d_τ e^{r_τ²Δ})^{1/2} M_τ'|²` with the gradient `M_τ'` of `M_τ`. If the norm of `q_τ` in `L²` is at most `b(τ)`, then the norm of `f(h_t) - M_s(h_s)` in `L⁴` is at most
`(C ∫_s^t b)^{1/2}`.

Form. For the chain with the base `(r_s,k)`. The fourth moment is stated, and `chainNoiseMatrix … r₀ τ` is `(α d_τ e^{r_τ²Δ})^{1/2}` of Section 9. All functions grow at most polynomially, so all integrals converge. `C = 9`, from `ScaleFourthMoment.Stmt` after the substitution `r = r₀e^{-τ}`. -/
def ChainFourthMoment.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → IsFerroParam B.g (-B.lam) → 0 < B.r₀ → ∀ s t : ℝ, s ≤ t → ∀ (k : B.Fld) (f : B.Fld → ℝ), IsTrialFunction f →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom s k φ H P →
      let M : ℝ → B.Fld → ℝ := fun τ k' => ∫ k'', f k'' ∂B.stepLaw τ t k'
      let q : ℝ → B.Fld → ℝ := fun τ k' => sqNorm (chainNoiseMatrix B.N B.ε B.r₀ τ *ᵥ spinGradient (M τ) k')
      (∀ τ ∈ Set.Icc s t, Differentiable ℝ (M τ) ∧ Integrable (fun ω => q τ (B.path H ω τ) ^ 2) P) ∧
      Integrable (fun ω => (f (B.path H ω t) - M s k) ^ 4) P ∧
      ∀ b : ℝ → ℝ, IntervalIntegrable b volume s t → (∀ τ ∈ Set.Icc s t, 0 ≤ b τ ∧ ∫ ω, q τ (B.path H ω τ) ^ 2 ∂P ≤ b τ ^ 2) →
        ∫ ω, (f (B.path H ω t) - M s k) ^ 4 ∂P ≤ C * (∫ τ in s..t, b τ) ^ 2

/-- **Lemma 20.13, Fluctuations of the cubic function** (`l.lower.fluct`, line 9195). Paper: "If the function `a` depends only on `h_0`, then
`E[(∑ₓ a(x)(ψ(x) - ψ̄(x)))⁴ | h_0]^{1/2} ≤ Ξ^C ε² r_0^α ∑ₓ a(x)² ρ_0(x)^{20}`."

Form. For every value `k` of `h_0` and every fixed function `a`, with the chain that belongs to `(r_0, k)`. Integrability is asserted. -/
def LowerFluctuation.Stmt : Prop :=
  ForLowerConstants fun S G => ForLowerBlocks S G fun C B => ∀ k a : B.Fld,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P →
      let Y : Ω → ℝ := fun ω => (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4
      Integrable Y P ∧ (∫ ω, Y ω ∂P) ^ (1 / 2 : ℝ) ≤ B.Ξ ^ C * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, a x ^ 2 * B.ρ 0 k x ^ 20

end Phi44Eps
