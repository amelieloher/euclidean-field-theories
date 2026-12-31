module

public import Phi44.Defs.S1314.Setup
public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S12.Forward
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The corrector: Lemma 14.2 (`l.columns`) and Lemma 14.3 (`l.colfield`), and the existence of `𝖯_R`

Also the identities (e.Ncolumn) linking the corrector to the responses of Section 12 (`CorrectorResponseBridge.Stmt`; at
every momentum of the torus, `TorusSectorResponseBridge.Stmt`), the
score identity (e.noisescore) (`NoiseScore.Stmt`) and the approximation of the corrector at a site by a bounded continuous
local function used in the proof of Theorem D (`CorrectorLocalApproximation.Stmt`); intermediate statements of proofs.

Objects of `Phi44.Defs.S1314.Corrector`: `𝖯_R u' = u` is `IsHResolvent μ mass g R u' u Gu`, the corrector `𝖭_R` is
`IsCorrector`, `‖·‖_R² = rNormSq`. A real function `Θ` of the field with `|Θ|_∞ ≤ a` and `|∂Θ|_∞ ≤ a'` (suprema over all
fields of `|Θ|` and of the `ℓ²` norm of its gradient, line 5129) is written with the bounds `a`, `a'` as hypotheses; this is the
paper's statement with `a = |Θ|_∞`, `a' = |∂Θ|_∞` and no junk value of a supremum.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44

/-- **Background** (line 5128, "`𝖯_R := R^{-2}(ℋ + R^{-2})^{-1}`"): on every torus, at every mass and `g > 0`, for `R > 0` and
every square-integrable vector field `u'`, `𝖯_R u'` exists and is unique (Lax–Milgram: `ℋ ≥ 0` by (e.witten), and the form
`‖u‖² + R²⟨u, ℋu⟩` is closed on `HVecDomain`). -/
def HResolventExistsUnique.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g → ∀ R : ℝ, 0 < R →
    ∀ u' : TorusField L → TorusSite L → ℂ, (∀ y, MemLp (fun φ => u' φ y) 2 (torusGibbs L mass g)) →
      (∃ u Gu, IsHResolvent (torusGibbs L mass g) mass g R u' u Gu) ∧
      ∀ u₁ Gu₁ u₂ Gu₂, IsHResolvent (torusGibbs L mass g) mass g R u' u₁ Gu₁ →
        IsHResolvent (torusGibbs L mass g) mass g R u' u₂ Gu₂ →
          ∀ y, (fun φ => u₁ φ y) =ᵐ[torusGibbs L mass g] fun φ => u₂ φ y

/-- **Lemma 14.2** (`l.columns`, paper lines 5141–5151, proof 5073–5102, "The corrector").

Paper: "On the tuned torus let `R ≥ 1`. (i) For sets `U` and `U'` of sites, the operator `1_U 𝖯_R 1_{U'}` has norm at most
`2e^{−d(U,U')/(8R)}`. (ii) For a real function `Θ` of the field and a real function `h` on the torus,
`‖𝖭_RΘh − 𝖯_R(Θh)‖_R ≤ (|Θ|_∞ + R|∂Θ|_∞) R|∇h| + 2R|∂Θ|_∞|h|`."

Lean form and differences.
* STATED FOR EVERY TORUS of side `L ≥ 3`, every mass and every `g > 0`: the proof uses only (e.bonds), (e.witten), `ℋ ≥ 0`,
  Lemma 13.3 (`KernelTorus.Stmt`, also for every torus) and that every site has eight distinct neighbours (`L ≥ 3`, automatic on
  the tuned tori).
* (i): for every `u'` supported in `U'` and `u = 𝖯_R u'`, `‖1_U u‖² ≤ (2e^{−d/(8R)})² ‖u'‖²`, as lower integrals.
* (ii): `Θ` is differentiable with the bounds `a`, `a'` (module docstring), `h` real; the difference has a weak gradient in the
  form domain (asserted, `∃ Gd`), and its `‖·‖_R²` is at most the square of the bound. -/
def Corrector.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (mass g : ℝ), 0 < g → ∀ R : ℝ, 1 ≤ R →
    -- (i)
    (∀ (U U' : Finset (TorusSite L)) (u' u : TorusField L → TorusSite L → ℂ) (Gu : TorusSite L → TorusField L → TorusSite L → ℂ),
      (∀ φ y, y ∉ U' → u' φ y = 0) → IsHResolvent (torusGibbs L mass g) mass g R u' u Gu →
      ∫⁻ φ, ∑ x ∈ U, ‖u φ x‖ₑ ^ 2 ∂torusGibbs L mass g ≤
        ENNReal.ofReal ((2 * Real.exp (-(siteSetDist U U' / (8 * R)))) ^ 2) * sqNormField (torusGibbs L mass g) u') ∧
    -- (ii)
    ∀ (N : TorusField L → TorusSite L → ℂ) (GN : TorusSite L → TorusField L → TorusSite L → ℂ),
      IsCorrector (torusGibbs L mass g) mass g R N GN →
    ∀ (Θ : TorusField L → ℝ) (a a' : ℝ), Differentiable ℝ Θ → (∀ φ, |Θ φ| ≤ a) →
      (∀ φ, ∑ x, partialAt Θ x φ ^ 2 ≤ a' ^ 2) → 0 ≤ a' →
    ∀ (h : TorusSite L → ℝ) (u : TorusField L → TorusSite L → ℂ) (Gu : TorusSite L → TorusField L → TorusSite L → ℂ),
      IsHResolvent (torusGibbs L mass g) mass g R (fun φ x => (Θ φ * h x : ℝ)) u Gu →
      ∃ Gd, HVecDomain (torusGibbs L mass g) (fun φ x => N φ x * (Θ φ * h x : ℝ) - u φ x) Gd ∧
        rNormSq (torusGibbs L mass g) mass g R (fun φ x => N φ x * (Θ φ * h x : ℝ) - u φ x) Gd ≤
          ((a + R * a') * R * Real.sqrt (gradSqSites h) + 2 * R * a' * Real.sqrt (normSqSites h)) ^ 2

/-- **Lemma 14.3** (`l.colfield`, paper lines 5186–5197, proof 5119–5144, "The corrector as a random field").

Paper: "On the tuned torus: (i) Let `R ≥ 1` and `0 ≤ j ≤ M`, let `E` be an event of `φ_j` with `ℙ(E) ≤ γ`, where `0 < γ ≤ 1`, and let
`ρ = ℓ_j/R + R/ℓ_j`. If `ℓ_M ≥ C(1 + |log γ|) max{ℓ_j, R}`, then `ℓ_j^{-4} 𝔼[1_E ∑_x e^{−2c|x|/ℓ_j} 𝖭_R(x)²] ≤ Cρ⁶γ^{1/5}`, where
`c` is the constant of (T2) of Proposition 11.x. (ii) Let `0 ≤ n ≤ j ≤ M`, let `x` be a site and let `Θ` be a function of the
field. Then `|𝔼[(𝖭_{ℓ_n}(x) − 𝔼[𝖭_{ℓ_n}(x)])Θ]| ≤ C(|Θ|_∞ + ℓ_j|∂Θ|_∞) b^{−2κ(j−n)}`."

Lean form and differences.
* Order: the setup, then `c`, then `∃ C`, then `g`, the torus, the event, the scales. GENERALIZATION: (i) is stated for
  EVERY `c > 0` (with `C` depending on `c`), not only for the constant of (T2); the proof uses `c` only to choose the cut-off
  radius `r`, and the statement with the constant of (T2) is the instance. This avoids naming a constant of another section.
* `𝔼[1_E F]` for a function `F` of the spins and an event `E` of `φ_j` is `∫_E ∫ F d(law of the spins given φ_j) d(law of φ_j)`
  (`spinsLawGiven`, as in `ResponseStep.Stmt`), a lower integral; `E` is a measurable set of fields of level `j`.
* (ii): `Θ` real, differentiable, with the bounds `a ≥ |Θ|_∞`, `a' ≥ |∂Θ|_∞`. -/
def CorrectorRandomField.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∀ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
    ∀ M : ℕ, 1 ≤ M →
    -- (i)
    (∀ R : ℝ, 1 ≤ R → ∀ (j : ℕ) (hj : j ≤ M) (E : Set (TorusField (D.levSide M j))), MeasurableSet E →
      ∀ γ ∈ Set.Ioc (0 : ℝ) 1, T.law M j E ≤ ENNReal.ofReal γ →
      C * (1 + |Real.log γ|) * max (D.ell j) R ≤ D.ell M →
      ∀ (N : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
        (GN : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsCorrector (T.gibbs M) (T.lam M) g R N GN →
        ENNReal.ofReal ((D.ell j ^ 4)⁻¹) *
          ∫⁻ ψ in E, ∫⁻ φ, ∑ x, ENNReal.ofReal (Real.exp (-(2 * c * torusDist x 0 / D.ell j))) * ‖N φ x‖ₑ ^ 2
            ∂(depthChain D.b D.Q M (T.lam M) g).spinsLawGiven j hj ψ ∂T.law M j ≤
          ENNReal.ofReal (C * (D.ell j / R + R / D.ell j) ^ 6 * γ ^ (1 / 5 : ℝ))) ∧
    -- (ii)
    ∀ (n j : ℕ), n ≤ j → j ≤ M → ∀ (x : TorusSite (D.side M))
      (N : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
      (GN : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
      IsCorrector (T.gibbs M) (T.lam M) g (D.ell n) N GN →
      ∀ (Θ : TorusField (D.side M) → ℝ) (a a' : ℝ), Differentiable ℝ Θ → (∀ φ, |Θ φ| ≤ a) →
        (∀ φ, ∑ y, partialAt Θ y φ ^ 2 ≤ a' ^ 2) → 0 ≤ a' →
        ‖∫ φ, (N φ x - ∫ ψ, N ψ x ∂T.gibbs M) * (Θ φ : ℂ) ∂T.gibbs M‖ ≤
          C * (a + D.ell j * a') * (D.b : ℝ) ^ (-(2 * D.kap * ((j : ℝ) - n)))

/-- **Intermediate statement (e.Ncolumn)** (paper lines 5128–5135): "Its mean at every site is
`R^{-2}⟨1, (ℋ(0) + R^{-2})^{-1}1⟩ = (R²𝒜_R)^{-1}`. By (e.intertwine) and (e.ZR), `(ℋ + R^{-2})∂Z_R = 𝒜_R∂X = 𝒜_RL^{-2}`, so that
`L²∂Z_R = R²𝒜_R 𝖭_R` and `R²𝒜_R = α_R + R²‖X‖^{-2} ≥ 1`. Testing `(ℋ + R^{-2})𝖭_R = R^{-2}` with `𝖭_R` gives
`𝔼[𝖭_R(x)²] ≤ 𝔼[𝖭_R(x)] ≤ 1`." Used at lines 5223 (Lemma 14.3 (ii)), 5186, 5216 and 5237 (Lemma 14.4).

Lean form. On every torus, every mass and `g > 0`, `R > 0`: for the response `(A, Z_R, ∂Z_R)` to the wave `X = wave 0` of
Section 12 (`IsResponse`; `A = 𝒜_R` by `KernelTorus.Stmt`) and the corrector `𝖭_R` (`IsCorrector`): `R²A ≥ 1`, and at every site
`L²∂Z_R = R²A𝖭_R` a.e., `𝔼[𝖭_R(x)] = (R²A)^{-1}` and `𝔼|𝖭_R(x)|² ≤ (R²A)^{-1}`. The proof: (e.intertwine) in the weak form
(differentiate the scalar equation in distributions, integrate by parts), uniqueness in `HResolventExistsUnique.Stmt`, the
translation invariance of the Gibbs measure, and the test of the vector equation with `𝖭_R`. The second identity
`R²𝒜_R = α_R + R²‖X‖^{-2}` is (e.identities) of Section 12. -/
def CorrectorResponseBridge.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g → ∀ R : ℝ, 0 < R →
    ∀ (A : ℝ) (Z : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ),
      IsResponse (torusGibbs L mass g) (wave 0) (waveCoeff 0) R A Z G →
    ∀ (N : TorusField L → TorusSite L → ℂ) (GN : TorusSite L → TorusField L → TorusSite L → ℂ),
      IsCorrector (torusGibbs L mass g) mass g R N GN →
      1 ≤ R ^ 2 * A ∧ ∀ x : TorusSite L,
        (∀ᵐ φ ∂torusGibbs L mass g, (L : ℂ) ^ 2 * G φ x = ((R ^ 2 * A : ℝ) : ℂ) * N φ x) ∧
        (∫ φ, N φ x ∂torusGibbs L mass g) = (((R ^ 2 * A)⁻¹ : ℝ) : ℂ) ∧
        ∫ φ, ‖N φ x‖ ^ 2 ∂torusGibbs L mass g ≤ (R ^ 2 * A)⁻¹

/-- **Intermediate statement: (e.Ncolumn) at every momentum of the torus** (paper lines 4967–4971 in the proof of Theorem D,
Step 3, and line 5168 in the proof of Lemma 14.2 (ii)). Paper, line 4967: "Since
`∂(−𝓛 + r^{-2})^{-1} = (ℋ + r^{-2})^{-1}∂` and `∂_xX(p) = L^{-2}e^{ip·x}`, `∂_xZ_r(p) = r²𝒜_r(p)L^{-2}e^{ip·x}𝖳_xv_p`,
`v_p = r^{-2}(ℋ(p) + r^{-2})^{-1}1`"; line 5166: "The vector field `x ↦ e^{iq·x}` lies in the sector `q`, with the function
`1`, and `𝖯_R` preserves the sectors."

Lean form. On every torus, every mass and `g > 0`, `R > 0`, every momentum `p = 2πj/L` (`wavePhase j x = p·x`): for the
response `(A, Z_R, ∂Z_R)` to the wave `X = wave j` (`IsResponse`; `A = 𝒜_R(p)` by `KernelTorus.Stmt`) and `u = 𝖯_R e_p`, the
resolvent applied to the vector field `e_p(x) = e^{ip·x}` (`IsHResolvent`):
* `L²∂_xZ_R = R²A u(x)` a.e. at every site (the weak derivative of the scalar equation is `(ℋ + R^{-2})∂Z_R = A∂X = AL^{-2}e_p`,
  and uniqueness in `HResolventExistsUnique.Stmt`);
* `u(x) = e^{ip·x}𝖳_x u(0)` a.e. at every site (the field `u` is in the sector `p`, with the function `v_p = u(0)`; translation
  invariance of the Gibbs measure and uniqueness);
* `𝔼[u(0)] = (R²A)^{-1}`.
At `j = 0`, `u` is the corrector and the first and last clauses are those of `CorrectorResponseBridge.Stmt`, which keeps the
moment bound. That `v_p = u(0)` is `r^{-2}(ℋ(p) + r^{-2})^{-1}1` for the form `hpForm`, and the bound `‖v_p − v_0‖ ≤ 8r²|p|`
of line 4971, are steps of the proof of Theorem D (translation invariance and the expansion of the bond term). -/
def TorusSectorResponseBridge.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g → ∀ R : ℝ, 0 < R →
    let μ := torusGibbs L mass g
    ∀ (j : TorusSite L) (A : ℝ) (Z : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ),
      IsResponse μ (wave j) (waveCoeff j) R A Z G →
      ∀ (u : TorusField L → TorusSite L → ℂ) (Gu : TorusSite L → TorusField L → TorusSite L → ℂ),
        IsHResolvent μ mass g R (fun _ x => Complex.exp (wavePhase j x * Complex.I)) u Gu →
          (∀ x, ∀ᵐ ψ ∂μ, (L : ℂ) ^ 2 * G ψ x = ((R ^ 2 * A : ℝ) : ℂ) * u ψ x) ∧
          (∀ x, ∀ᵐ ψ ∂μ, u ψ x = Complex.exp (wavePhase j x * Complex.I) * torusShift L x (fun ψ => u ψ 0) ψ) ∧
          (∫ ψ, u ψ 0 ∂μ) = (((R ^ 2 * A)⁻¹ : ℝ) : ℂ)

/-- **Intermediate statement (e.noisescore)** (paper lines 5210–5215, in the proof of Lemma 14.3): "The noise
`ξ` in `φ_j = ℓ^{-1}B_jφ + ξ` is Gaussian and independent of `φ`, and its covariance `Σ` satisfies `‖Σ^{-1}‖ ≤ C`. So for bounded
functions `Θ` of `φ_j`, `∂E[Θ | φ] = ℓ_j^{-1}B_j^* E[Θ Σ^{-1}ξ | φ]`, where `e·Σ^{-1}ξ` has variance at most `C` for every unit
vector `e`." Used through its Cauchy–Schwarz consequence: at line 5216 (`|∂τ| ≤ Cℓ^{-1}τ^{1/2}` for `τ = P(E | φ)`) and at
line 5268 ((e.lifted), for the bounded function `v'`). The weak chain rule `LiftGradient.Weak.Stmt` of Section 12 needs a weak
gradient of `Θ`, which these bounded functions need not have.

Lean form: that consequence, `|∂E[Θ | φ]|² ≤ Kℓ_j^{-2} E[|Θ|² | φ]` at every spin field `φ`, with `E[· | φ]` the forward
conditional expectation `condExpDown` of the chain from the spins (extended level `0`) to `φ_j` (extended level `j + 1`), for
every bounded measurable complex `Θ`; `E[Θ | φ]` is differentiable. `K` depends on `b` only (the bounds `‖Σ^{-1}‖ ≤ C` and
`‖B_j‖ ≤ C` of the Gaussian chain; the bare mass and the coupling do not enter the forward law). Proof: Gaussian integration by
parts and Bessel's inequality for the orthonormal coordinates of `Σ^{-1/2}ξ` (`LiftLaw.Stmt` of Section 12 gives the form of the
forward law). -/
def NoiseScore.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], ∃ K > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] (mass g : ℝ),
    let Ch := depthChain b Q M mass g
    ∀ (j : ℕ) (h : 0 + (j + 1) ≤ Ch.M + 1) (Θ : TorusField (Ch.extSide (0 + (j + 1))) → ℂ),
      Measurable Θ → (∃ a : ℝ, ∀ ψ, ‖Θ ψ‖ ≤ a) →
      Differentiable ℝ (Ch.condExpDown 0 (j + 1) h Θ) ∧
      ∀ φ, ∑ x, ‖partialAt (Ch.condExpDown 0 (j + 1) h Θ) x φ‖ ^ 2 ≤
        K / Ch.extEll (j + 1) ^ 2 * (Ch.condExpDown 0 (j + 1) h (fun u => ((‖Θ u‖ ^ 2 : ℝ) : ℂ)) φ).re

/-- **Intermediate statement: the corrector at a site is nearly a local function** (proof of Theorem D, Step 3, paper lines
4977–4985). Paper: "`v_0 = r^{-2}∫_0^∞ e^{-t/r²}ῡ_t dt`, `ῡ_t = e^{-tℋ(0)}1`, `‖ῡ_t‖ ≤ 1`. … `ῡ_t(φ) =
E_φ[∑_y υ_y(t)]`, and `0 ≤ ῡ_t ≤ e^{|λ_M|t}` by (e.walkbound). Let `ῡ^ρ_t` be the same quantity for the dynamics in the box
`|x|_∞ ≤ ρ` with the mass `λ_c` and zero field outside, a bounded continuous function of finitely many spins independent of `M`.
… For large `t'`, then large `ρ`, and `M ≥ M₀(ε, t', ρ)`, the function `v_0` is within `ε` in `L²` of
`ṽ = r^{-2}∫_0^{t'} e^{-t/r²}ῡ^ρ_t dt`." Used at line 4987 (the law of `Θ_R` converges by Theorem 2.x, and mixing).

Lean form. `v_0 = r^{-2}(ℋ(0) + r^{-2})^{-1}1` is the corrector `𝖭_r` at the site `0` (`IsCorrector` at the length `r`; the
corrector is in the sector `0`, line 5129, so `𝖭_r(x) = 𝖳_x v_0`). In the setup and for `g` small, for every `r ≥ 1` and `ε > 0`
there are a radius `ρ`, a depth `M₀` and a bounded continuous function `f` of the spins in the box `|x|_∞ ≤ ρ` (`box ρ` of
Part I, read on the torus through `x ↦ x mod L`), independent of `M`, with `‖𝖭_r(0) − f‖_{L²} ≤ ε` on every tuned torus of
depth `M ≥ M₀`. The proof uses (e.iterate), (e.walkbound) and (e.compare) of `Phi44.WalkBounds.Stmt` (Part I), the moments
(S3), Lemmas 13.1 and 13.3 and the conditional form `ῡ_t(φ) = E_φ[∑_y υ_y(t)]` of the first variation. -/
def CorrectorLocalApproximation.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
    ∀ r : ℝ, 1 ≤ r → ∀ ε > (0 : ℝ),
      ∃ (ρ M₀ : ℕ) (f : (box ρ → ℝ) → ℝ), Continuous f ∧ (∃ a : ℝ, ∀ u, |f u| ≤ a) ∧
        ∀ M ≥ M₀, 1 ≤ M →
        ∀ (N : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
          (GN : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
          IsCorrector (T.gibbs M) (T.lam M) g r N GN →
          eLpNorm (fun ψ => N ψ 0 - ((f fun x => ψ (toTorusSite (D.side M) x.1) : ℝ) : ℂ)) 2 (T.gibbs M) ≤
            ENNReal.ofReal ε

end Phi44
