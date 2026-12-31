module

public import Phi44Eps.Statements.S20.ChainStatements

/-!
# Section 20.6: the gain, Lemmas 20.8 to 20.12 (paper, lines 8946–9193)

* The free chain `h⁰` is not defined by a choice: `B.IsFreeChain p q` says that `q : t ↦ h⁰_t` solves e.lower.sde with the linear drift and the same noise as `p : t ↦ h_t`. The noise is eliminated: the difference of the two equations is
  `h⁰_t - h_t = ∫₀ᵗ α d_s e^{r_s²Δ} (G_s⁰ h⁰_s - m_s(h_s)) ds`.
* "Given `h_0`": as in `S20/ChainStatements`, for every chain with the base `(r_0, k)` and every value `k` of `h_0`.
* `B.I₁`, `B.I₂` are the numbers `𝓘₁`, `𝓘₂`. Products such as `k_t k_{t'}` are convolutions, that is products of symbols; `𝒞ᵘ_{t,t'}(x)²` is the square of a number (line 8991).
* `‖v‖² = E[|v|²]` (line 8662). Functions of `h_0` alone are integrated over `B.obsLaw 0`; `𝒴` is a function of the path, so `‖𝒴‖²` is a mean over a chain.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

namespace LowerBlock

variable (B : LowerBlock)

/-- `q : t ↦ h⁰_t`, `t ≥ 0`, is the free chain that belongs to the path `p : t ↦ h_t` (line 8957): "the solution of (e.lower.sde) with the linear drift `α d_t e^{r_t²Δ} G_t⁰ h⁰_t`, with the same Brownian motion and `h⁰_0 = h_0`." -/
structure IsFreeChain (p q : ℝ → B.Fld) : Prop where
  continuousOn : ContinuousOn q (Set.Ici 0)
  eq : ∀ t, 0 ≤ t → ∀ x, q t x = p t x + ∫ τ in (0 : ℝ)..t,
    B.α * B.d τ * (B.mat (B.symHeat τ) *ᵥ (B.mat (B.symG τ) *ᵥ q τ - fieldMean (torusCutLaw B.N B.ε B.g B.lam (B.len τ) (p τ)))) x

/-- `𝓘₂ = 2 ∫₀^{K-1} ∫₀^{K-1} σ_t σ_{t'} ∑ₓ 𝒞ᵘ_{t,t'}(x)² (k_t k_{t'})(x) dt dt'` (e.lower.I2, line 8997). -/
noncomputable def I₂ : ℝ :=
  2 * ∫ t in (0 : ℝ)..B.last, ∫ t' in (0 : ℝ)..B.last, B.σ t * B.σ t' * ∑ x, B.op (B.symCovU t t') x ^ 2 * B.op (B.symk t * B.symk t') x

/-- `𝓘₁ = 2 g_* ∫₀^{K-1} σ_t r_t^{-ε} ∑ₓ Ψ_{t,t}(x)³ dt` (line 9039). -/
noncomputable def I₁ : ℝ := 2 * B.gStar * ∫ t in (0 : ℝ)..B.last, B.σ t * B.len t ^ (-B.ε) * ∑ x, B.op (B.symPsi t t) x ^ 3

/-- `𝒱_s(a;b,b') = d_s ∑_{y,y',z,z'} V₂(y,y',z,z') a(y) b(z) b'(z')` with `V₂` of the torus at the length `r_s` (line 9078). -/
noncomputable def quartic (s : ℝ) (a b b' : B.Fld) : ℝ :=
  B.d s * ∑ y, ∑ y', ∑ z, ∑ z', signedCumulant (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) ![y, y', z, z'] * a y * b z * b' z'

/-- `β_{s,t}(x) = ∑_y (𝒦_{s,t} Θ_s)(x,y)` as a function of `h_s = k` (line 9070). -/
noncomputable def responseRow (s t : ℝ) (k : B.Fld) (x : TorusSite B.N) : ℝ := ∑ y, (B.mat (B.symKer s t) * B.theta s k) x y

end LowerBlock

/-! ### The free chain and Lemma 20.9 -/

/-- **The free chain** (line 8957, e.lower.freecov). Paper: "The propagator of the drift from `s` to `t` is `(A+D_t)(A+D_s)⁻¹`. So `h⁰` is Gaussian given `h_0`, with `E[h⁰_t | h_0] = (d_t/d_0) 𝒰⁰_{0,t} h_0`,
`cov(h⁰_s,h⁰_t | h_0) = (D_s-D_0)(A+D_t)(A+D_0)⁻¹`, `s ≤ t`. In particular, `cov(h⁰_s(y),u⁰_t(x) | h_0) = 𝒞_{s,t}(x-y)`"; line 8991: "[`𝒞ᵘ_{t,t'}`] is the covariance of `u⁰_t` and `u⁰_{t'}` given `h_0`."

Form. For every continuous path `p` there is exactly one `q`. Then, for every chain with the base `(r_0,k)` and `Q ω` the free chain of the path of `ω`, the process `(h⁰_t(x))` is Gaussian with these means and covariances. No smallness. -/
def FreeChain.Stmt : Prop :=
  ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → IsFerroParam B.g (-B.lam) → 0 < B.r₀ →
    (∀ p : ℝ → B.Fld, ContinuousOn p (Set.Ici 0) → ∃ q, B.IsFreeChain p q ∧ ∀ q', B.IsFreeChain p q' → ∀ t, 0 ≤ t → q' t = q t) ∧
    ∀ (k : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P →
    ∀ Q : Ω → ℝ → B.Fld, (∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω)) →
      IsGaussianProcess (fun (i : Set.Ici (0 : ℝ) × TorusSite B.N) ω => Q ω i.1 i.2) P ∧
      (∀ t, 0 ≤ t → ∀ x, ∫ ω, Q ω t x ∂P = B.d t / B.d 0 * (B.mat (B.symU 0 t) *ᵥ k) x) ∧
      (∀ s t, 0 ≤ s → s ≤ t → ∀ x y,
        cov[fun ω => Q ω s y, fun ω => Q ω t x; P] = B.op (fun X => (B.symD s X - B.symD 0 X) * (B.symA X + B.symD t X) * B.symG 0 X) (x - y) ∧
        cov[fun ω => Q ω s y, fun ω => B.u t (Q ω t) x; P] = B.op (B.symCov s t) (x - y)) ∧
      ∀ t t', 0 ≤ t → 0 ≤ t' → ∀ x y, cov[fun ω => B.u t (Q ω t) x, fun ω => B.u t' (Q ω t') y; P] = B.op (B.symCovU t t') (x - y)

/-- **Lemma 20.9, Comparison with the free chain** (`l.lower.free`, line 8964). Paper: "Let `0 ≤ t ≤ K-1` and `m ≥ 1`. The norms in `L^m` given `h_0` satisfy
`‖h_t(x) - h⁰_t(x)‖ ≤ C_m ε r_t^{-(3+α)/2} ρ_0(x)⁹`, `‖u_t(x) - u⁰_t(x)‖ ≤ Ξ^{C_m} ε r_t^{-(3-α)/2} ρ_0(x)⁹`, `|E[h⁰_t(x) | h_0]| ≤ C e^{-(3-α)t/2} r_t^{-(3+α)/2} ρ_0(x)`, `|E[u⁰_t(x) | h_0]| ≤ Ξ^C e^{-αt} r_t^{-(3-α)/2} ρ_0(x)`.
The conditional variances of `h⁰_t(x)` and `u⁰_t(x)` are at most `C r_t^{-(3+α)}` and `Ξ^C r_t^{-(3-α)}`."

Form. For every value `k` of `h_0`. The bounds of the `L^m` norms are written for the `m`-th powers, `m` a natural number, with integrability; one constant `C` for each `m`. -/
def LowerFreeComparison.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ m : ℕ, ForLowerBlocks S G fun C B => ∀ t ∈ Set.Icc 0 B.last, ∀ (k : B.Fld) (x : TorusSite B.N),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P →
    ∀ Q : Ω → ℝ → B.Fld, (∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω)) →
      (Integrable (fun ω => |B.path H ω t x - Q ω t x| ^ m) P ∧
        ∫ ω, |B.path H ω t x - Q ω t x| ^ m ∂P ≤ (C * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ 0 k x ^ 9) ^ m) ∧
      (Integrable (fun ω => |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ^ m) P ∧
        ∫ ω, |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ^ m ∂P ≤ (B.Ξ ^ C * B.ε * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x ^ 9) ^ m) ∧
      |∫ ω, Q ω t x ∂P| ≤ C * Real.exp (-((3 - B.α) * t / 2)) * B.len t ^ (-((3 + B.α) / 2)) * B.ρ 0 k x ∧
      |∫ ω, B.u t (Q ω t) x ∂P| ≤ B.Ξ ^ C * Real.exp (-(B.α * t)) * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x ∧
      Var[fun ω => Q ω t x; P] ≤ C * B.len t ^ (-(3 + B.α)) ∧ Var[fun ω => B.u t (Q ω t) x; P] ≤ B.Ξ ^ C * B.len t ^ (-(3 - B.α))

/-! ### Lemma 20.10 -/

/-- **Lemma 20.10, The square** (`l.lower.square`, line 8993). Paper: "With" `𝓘₂` of e.lower.I2 "we have `| ‖𝒴‖² - 𝓘₂ ‖w̄‖² | ≤ Ξ^C ε² 𝒩`."

Form. `F` is admissible with the bound `𝒩` and `Ξ^{C₂} ε² ≤ 1` (line 8785); `C` does not depend on `C₂`. For every chain without cutoff. Integrability is asserted. -/
def LowerSquare.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ C₁ : ℝ, ForLowerBlocks S G fun C B => ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.HasInput C₁ F 𝒩 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
      Integrable (fun ω => sqNorm (B.termY F (B.path H ω))) P ∧ Integrable (fun k => sqNorm (B.wbar F k)) (B.obsLaw 0) ∧
      |∫ ω, sqNorm (B.termY F (B.path H ω)) ∂P - B.I₂ * ∫ k, sqNorm (B.wbar F k) ∂B.obsLaw 0| ≤ B.Ξ ^ C * B.ε ^ 2 * 𝒩

/-! ### Lemma 20.11 -/

/-- **The exact relations of `Ψ`** (e.lower.exact, line 9031). Paper: "`α G_s⁰ 𝒦_{s,t} = ∂_s Ψ_{s,t}`, `G_s⁰ 𝒞_{s,t} = Ψ_{s,t}`, `Ψ_{0,t} = 0`."

Form. Equations of the symbols at every value `X ≥ 0` of `-Δ`, which give those of the kernels (`TorusFunctionalCalculus.Stmt`). `Ψ_{0,t} = 0` is `LowerBlock.symPsi_zero`. -/
def PsiRelations.Stmt : Prop :=
  ∀ B : LowerBlock, 0 ≤ B.ε → B.ε ≤ 1 / 5 → 0 < B.r₀ → ∀ s t X : ℝ, 0 ≤ X →
    HasDerivAt (fun s' => B.symPsi s' t X) (B.α * (B.symG s X * B.symKer s t X)) s ∧ B.symG s X * B.symCov s t X = B.symPsi s t X

/-- **Step 1 of the proof of Lemma 20.11** (e.lower.reduced, line 9072; intermediate statement). Paper: "we have shown
`E[⟨w,ℳ⟩] = E[∑ₓ w(x) w̄(x) ∫₀^{K-1} α ∫₀ᵗ E[σ_t u_t(x)² β_{s,t}(x) | h_0] ds dt] + O(Ξ^C ε² 𝒩)`."

Form. `w` and `w̄` are functions of `h_0`, so the inner conditional mean is left out. `C` depends on `C₁` and `C₂` (line 8785: `C₂` is chosen before these exponents). For every chain without cutoff. Integrability is asserted. -/
def LowerMixedReduction.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ C₁ C₂ : ℝ, ForLowerBlocks S G fun C B => B.Ξ ^ C₂ * B.ε ^ 2 ≤ 1 → ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.IsAdmissible C₁ C₂ (-1) F 𝒩 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
      let Y : Ω → ℝ := fun ω => ∑ x, B.w F (B.path H ω 0) x * B.wbar F (B.path H ω 0) x *
        ∫ t in (0 : ℝ)..B.last, B.α * ∫ s in (0 : ℝ)..t, B.σ t * B.u t (B.path H ω t) x ^ 2 * B.responseRow s t (B.path H ω s) x
      Integrable Y P ∧ Integrable (fun k => B.w F k ⬝ᵥ B.termM F k) (B.obsLaw 0) ∧
      |∫ k, B.w F k ⬝ᵥ B.termM F k ∂B.obsLaw 0 - ∫ ω, Y ω ∂P| ≤ B.Ξ ^ C * B.ε ^ 2 * 𝒩

/-- **Step 3 of the proof of Lemma 20.11** (e.lower.shape, line 9096; intermediate statement). Paper: "We show that
`𝒱_s(𝒦ˣ;𝒞ˣ,𝒞ˣ) = 6 g_* r_s^{-ε} ∑_z (G_s⁰ 𝒦_{s,t})(z) (G_s⁰ 𝒞_{s,t})(z)² + O(Ξ^C e^{-(t-s)} ε² r_s^{-(3-α)})`", where `𝒦ˣ = 𝒦_{s,t}(x-·)` and `𝒞ˣ = 𝒞_{s,t}(x-·)` (line 9080), for `0 ≤ s ≤ t ≤ K-1`. -/
def LowerFourthCumulantShape.Stmt : Prop :=
  ForLowerConstants fun S G => ForLowerBlocks S G fun C B => ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ x : TorusSite B.N,
    let a : B.Fld := fun y => B.op (B.symKer s t) (x - y)
    let b : B.Fld := fun z => B.op (B.symCov s t) (x - z)
    |B.quartic s a b b - 6 * B.gStar * B.len s ^ (-B.ε) * ∑ z, B.op (B.symG s * B.symKer s t) z * B.op (B.symG s * B.symCov s t) z ^ 2| ≤
      B.Ξ ^ C * Real.exp (-(t - s)) * B.ε ^ 2 * B.len s ^ (-(3 - B.α))

/-- **Lemma 20.11, The response to a long wave** (`l.lower.mixed`, line 9035). Paper: "With `𝓘₁ := 2 g_* ∫₀^{K-1} σ_t r_t^{-ε} ∑ₓ Ψ_{t,t}(x)³ dt` we have `|E[⟨w,ℳ⟩] - 𝓘₁ E[⟨w,w̄⟩]| ≤ Ξ^C ε² 𝒩`."

Form. `C` depends on `C₁` and `C₂`: the third bound of Definition 20.3 enters with the factor `Ξ^{C₂/2} ε` (line 9058). `w`, `ℳ`, `w̄` are functions of `h_0`. Integrability is asserted. -/
def LowerMixed.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ C₁ C₂ : ℝ, ForLowerBlocks S G fun C B => B.Ξ ^ C₂ * B.ε ^ 2 ≤ 1 → ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.IsAdmissible C₁ C₂ (-1) F 𝒩 →
    Integrable (fun k => B.w F k ⬝ᵥ B.termM F k) (B.obsLaw 0) ∧ Integrable (fun k => B.w F k ⬝ᵥ B.wbar F k) (B.obsLaw 0) ∧
    |∫ k, B.w F k ⬝ᵥ B.termM F k ∂B.obsLaw 0 - B.I₁ * ∫ k, B.w F k ⬝ᵥ B.wbar F k ∂B.obsLaw 0| ≤ B.Ξ ^ C * B.ε ^ 2 * 𝒩

/-! ### Lemma 20.12 -/

/-- The integrand of `I(s)` (line 9139), with `p₃ = -p₁ - p₂`: `e^{-s Σ_α}/(|p₁|^α |p₂|^α |p₃|^α)`, `Σ_α = |p₁|^α + |p₂|^α + |p₃|^α`. For `α = 3/2`, `s = 1` it is `gammaTwoIntegrand`. -/
noncomputable def diagramIntegrand (α s : ℝ) (p : Space × Space) : ℝ :=
  Real.exp (-s * (‖p.1‖ ^ α + ‖p.2‖ ^ α + ‖-p.1 - p.2‖ ^ α)) / (‖p.1‖ ^ α * ‖p.2‖ ^ α * ‖-p.1 - p.2‖ ^ α)

/-- `I(s) = ∬ e^{-s Σ_α}/(|p₁|^α |p₂|^α |p₃|^α) dp₁dp₂/(2π)⁶` (line 9139). -/
noncomputable def diagramIntegral (α s : ℝ) : ℝ := (∫ p, diagramIntegrand α s p) / (2 * Real.pi) ^ 6

/-- **The integral `I(s)`** (lines 9139–9141 and e.lower.smallp, line 9156; intermediate statement). Paper: "`I(s) = s^{3-6/α} I(1)`, `I(1) = 9γ₂/(4π⁴) + O(ε)`"; "The part with `|p_i| ≤ b ≤ 1` for one `i` is at most `Cb`."

Form. For `0 < ε ≤ 1/5`; the integral converges absolutely. The second bound is for `s = 1` and `i = 1` (the integrand is symmetric in the three momenta), with `exp(-|p₁|^α-|p₂|^α-|p₃|^α)` in place of the larger integrand of e.lower.smallp. -/
def DiagramIntegral.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 5 →
    (∀ s : ℝ, 0 < s → Integrable (diagramIntegrand (alphaExp ε) s) ∧ diagramIntegral (alphaExp ε) s = s ^ (3 - 6 / alphaExp ε) * diagramIntegral (alphaExp ε) 1) ∧
    |diagramIntegral (alphaExp ε) 1 - 9 * gammaTwo / (4 * Real.pi ^ 4)| ≤ C * ε ∧
    ∀ b ∈ Set.Ioc (0 : ℝ) 1, ∫ p in {p : Space × Space | ‖p.1‖ ≤ b}, diagramIntegrand (alphaExp ε) 1 p ≤ C * b

/-- The order of the constants and the conditions in Lemma 20.12. The lemma is about explicit sums on a torus: neither the mass nor a good torus enters, only `R_g ≤ r_{K-1}`, `r_{-1} ≤ R` and a side `n ≥ n₀(ε,g,R)`. -/
def ForLargeLowerLengths (Rstar : ℝ) (P : ℝ → LowerBlock → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ cΞ ∈ Set.Ioo (0 : ℝ) 1, ∃ εstar : ℝ, 0 < εstar ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (R : ℝ), 0 < ε → ε < εstar → 0 < g → ∃ n₀ : ℕ, ∀ B : LowerBlock,
    B.ε = ε → B.g = g → B.cΞ = cΞ → n₀ ≤ B.N → lateLength Rstar ε g ≤ B.len B.last → B.len (-1) ≤ R → P C B

/-- **Lemma 20.12, The constants** (`l.lower.const`, line 9131), the first integral. Paper: "`|𝓘₁ - γ₂ ε² K| + |𝓘₂ - γ₂ ε² K| ≤ C Ξ^{-c} ε² K + Ξ^C ε²`."

Form. The two integrals are separate statements, and a bound for each gives the bound for the sum with another `C`. `c = C⁻¹`. The side `n₀` of the torus does not depend on `r_0` (line 9148: "Since the side of the torus is large, sums over
momenta may be replaced by integrals"; the lengths are in the compact interval `[R_g, R]`). `γ₂` is the number `gammaTwo` of Theorem H. -/
def LowerConstants.partFirst.Stmt : Prop :=
  ∀ᶠ Rstar in atTop, ForLargeLowerLengths Rstar fun C B => |B.I₁ - gammaTwo * B.ε ^ 2 * B.K| ≤ C * B.Ξ ^ (-C⁻¹) * B.ε ^ 2 * B.K + B.Ξ ^ C * B.ε ^ 2

/-- **Lemma 20.12, The constants** (`l.lower.const`, line 9131), the second integral; see `LowerConstants.partFirst.Stmt`. -/
def LowerConstants.partSecond.Stmt : Prop :=
  ∀ᶠ Rstar in atTop, ForLargeLowerLengths Rstar fun C B => |B.I₂ - gammaTwo * B.ε ^ 2 * B.K| ≤ C * B.Ξ ^ (-C⁻¹) * B.ε ^ 2 * B.K + B.Ξ ^ C * B.ε ^ 2

/-! ### Lemma 20.8 -/

/-- **Lemma 20.8, The gain** (`l.lower.gain`, line 8946). Paper: "The functions in (e.lower.terms) satisfy `‖w‖² - 2E[⟨w,ℳ⟩] + ‖𝒴‖² ≤ (1 - γ₂ε²K + CΞ^{-c}ε²K + Ξ^Cε²) 𝒩`."

Form. `F` is admissible with `𝒩` and `Ξ^{C₂}ε² ≤ 1`; `C` depends on `C₁` and `C₂`, and `c = C⁻¹`. The side of the torus is large depending on `ε`, `g`, `R` (Lemma 20.12). For every chain without cutoff. Integrability is asserted. -/
def LowerGain.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ C₁ C₂ : ℝ, ForLargeLowerBlocks S G fun C B => B.Ξ ^ C₂ * B.ε ^ 2 ≤ 1 → ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.IsAdmissible C₁ C₂ (-1) F 𝒩 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
      Integrable (fun k => sqNorm (B.w F k)) (B.obsLaw 0) ∧ Integrable (fun k => B.w F k ⬝ᵥ B.termM F k) (B.obsLaw 0) ∧
      Integrable (fun ω => sqNorm (B.termY F (B.path H ω))) P ∧
      ∫ k, sqNorm (B.w F k) ∂B.obsLaw 0 - 2 * ∫ k, B.w F k ⬝ᵥ B.termM F k ∂B.obsLaw 0 + ∫ ω, sqNorm (B.termY F (B.path H ω)) ∂P ≤
        (1 - gammaTwo * B.ε ^ 2 * B.K + C * B.Ξ ^ (-C⁻¹) * B.ε ^ 2 * B.K + B.Ξ ^ C * B.ε ^ 2) * 𝒩

/-! ### Checks -/

/-- `I(1)` for `α = 3/2` is the integral in `γ₂`. -/
theorem diagramIntegrand_three_halves (p : Space × Space) : diagramIntegrand (3 / 2) 1 p = gammaTwoIntegrand p := by
  simp only [diagramIntegrand, gammaTwoIntegrand]
  congr 2
  ring

theorem gammaTwo_eq : gammaTwo = 4 * Real.pi ^ 4 / 9 * diagramIntegral (3 / 2) 1 := by
  simp only [gammaTwo, diagramIntegral, diagramIntegrand_three_halves]

end Phi44Eps
