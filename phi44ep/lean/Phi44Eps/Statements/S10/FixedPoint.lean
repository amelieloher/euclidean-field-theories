module

public import Phi44Eps.Statements.S10.Comparison
public import Phi44Eps.Defs.P1a.Scaling

/-!
# The fixed point: Propositions 10.1 and 10.2, Lemma 10.3

Paper `paper/phi44eps.tex`, lines 3330–3396, 3417–3423, 3489–3546.

**The objects.** `W_*`, its derivatives, `y_*`, `g_*`, `P_*`, `μ_{n,*}` are `fixedW`, `fixedWDeriv`, `fixedMass`, `fixedCoupling`, `fixedProfile`, `fixedShape` of `P1a/Scaling.lean`: limits as `R → ∞` of the quantities of the critical field with
the coupling `g = 1`. They are functions of `ε` alone. The statements below assert that the limits exist and that they are the same for every coupling, and for the laws of Proposition 10.1. `χ̄_* = y_*/d₁` is written out as
`fixedMass ε / cutMass ε 1`, and `μ_{1,*} = P_*/χ̄_*` is `fixedShape ε 1` (asserted in `FixedPointData.Stmt`).

**The order of the proofs** (lines 3489–3546): Proposition 10.5, `CriticalLawDecay`, `FixedPointRate`; then `FixedPointUniqueness.partFunctional`, `.partDerivatives`; then `ZeroSourceForm`, `FixedPointCumulants` and
`FixedPointUniqueness.partShapes`; then `FixedPointData` and `FixedPointLimits`.

**Constants.** A statement that reads only `R_*` has the form of Theorem C (`P1a/FixedPoint.lean`): for all large `R_*`, for all large `c₁`, for all small `ε`, with constants that depend on `R_*` and `c₁`. It follows from the form with
`ForStaticConstants`, since `R_*` is chosen after `δ` and `g_w`. A statement about limits only has no constants.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### Proposition 10.2 -/

/-- **Two critical laws approach each other** (e.fix.decay, line 3496; intermediate statement, Steps 1 and 2 of the proof of Proposition 10.2). Paper: "Let `N₁ ≥ R_{g₁}` and `N₂ ≥ R_{g₂}`. We show that for a constant `c₁` and
`ϖ := ε - c₁ε²`, `dist_R + |g - g̃| ≤ Cε²R^{-ϖ}` for all `R ≥ 1`. … The same proof applies if one of the laws is transformed by an orthogonal map." The proofs of Proposition 10.2 (Step 3) and of the invariance in Lemma 10.3 use it. -/
def CriticalLawDecay.Stmt : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ Rstar : ℝ, R₀ ≤ Rstar →
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁ : ℝ, c₀ ≤ c₁ →
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    0 < rateExp c₁ ε ∧
    ∀ (g₁ g₂ : ℝ≥0∞) (N₁ N₂ : ℝ), 0 < g₁ → 0 < g₂ → lateLength Rstar ε g₁ ≤ N₁ → lateLength Rstar ε g₂ ≤ N₂ →
      ∀ (O : Space ≃ₗᵢ[ℝ] Space) (R : ℝ), 1 ≤ R →
        lawDistance ε O g₁ (criticalMass ε g₁) (N₁ * R) g₂ (criticalMass ε g₂) (N₂ * R) +
            ENNReal.ofReal |runningCoupling ε g₁ (criticalMass ε g₁) (N₁ * R) - runningCoupling ε g₂ (criticalMass ε g₂) (N₂ * R)| ≤
          ENNReal.ofReal (C * ε ^ 2 * R ^ (-rateExp c₁ ε))

/-- The test functions of Proposition 10.2 (line 3371): `q ∈ C²_c(ℝ³)` is "supported in the ball of radius `a` around `x`, with `C²` norm at most one". The `C²` norm is the maximum of the derivatives `∂^η q` with `|η| ≤ 2`, as in the
definition of unit tests; for `a = 1` this is `IsUnitTest x q`. -/
structure IsLocalTest (a : ℝ) (x : Space) (q : Space → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 q
  eq_zero : ∀ z, a < ‖z - x‖ → q z = 0
  bound : ∀ k ≤ 2, ∀ (i : Fin k → Fin 3) (z : Space), |coordDeriv i q z| ≤ 1

/-- **Proposition 10.2, Rate** (`p.fix.rate`, line 3364). Paper: "There is `ϖ = ε + O(ε²)` such that the following holds for the critical field with `0 < g ≤ ∞` and all `R ≥ R_g`. First, `|y_R - y_*| + |g_R - g_*| ≤ Cε²(R/R_g)^{-ϖ}`"
(e.fix.ratezero). "Second, let `a ≥ 1` and `x ∈ ℝ³`, let `h ∈ C²(ℝ³)` with `[h]_x < ∞`, and let `q, q' ∈ C²_c(ℝ³)` be supported in the ball of radius `a` around `x`, with `C²` norm at most one. Then
`|dW_R(h)[q] - dW_*(h)[q]| + |d²W_R(h)[q,q'] - d²W_*(h)[q,q']| ≤ C_a ε² (R/R_g)^{-ϖ} (1 + [h]_x)^{80}`" (e.fix.rate).

Form.
* Quantifiers and `ϖ = ε - c₁ε²` as in Theorem C (`FixedPoint.Stmt`), with the same `R_*` and `c₁`; `ε²(R/R_g)^{-ϖ}` is `lateError`. `0 < ϖ` is asserted.
* The starred quantities are the limits for `g = 1`. Since `ϖ > 0`, the bounds say that the quantities of the critical field converge to them for every `g` ("they exist and they do not depend on the coupling", line 3362).
* `[h]_x < ∞` for one `x` is `IsC2Source h`. That the law with the source `h^R` exists is asserted. -/
def FixedPointRate.Stmt : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ Rstar : ℝ, R₀ ≤ Rstar →
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁ : ℝ, c₀ ≤ c₁ →
  ∃ (ε₀ C : ℝ) (Ca : ℝ → ℝ), 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    0 < rateExp c₁ ε ∧
    ∀ g : ℝ≥0∞, 0 < g → CriticalObjectsWellDefined ε g ∧ ∀ R : ℝ, lateLength Rstar ε g ≤ R →
      |runningMass ε g (criticalMass ε g) R - fixedMass ε| + |runningCoupling ε g (criticalMass ε g) R - fixedCoupling ε| ≤ C * lateError c₁ Rstar ε g R ∧
      ∀ h : Space → ℝ, IsC2Source h → LatticeLawExists ε g (criticalMass ε g) (cutKernel ε R) (unitSource ε R h) ∧
        ∀ (a : ℝ) (x : Space) (q q' : Space → ℝ), 1 ≤ a → IsLocalTest a x q → IsLocalTest a x q' →
          |runningWDeriv ε g (criticalMass ε g) R h ![q] - fixedWDeriv ε h ![q]| +
            |runningWDeriv ε g (criticalMass ε g) R h ![q, q'] - fixedWDeriv ε h ![q, q']| ≤
              Ca a * lateError c₁ Rstar ε g R * (1 + c2Amplitude h x) ^ 80

/-! ### Proposition 10.1 -/

/-- The hypotheses of Proposition 10.1 (line 3345): "For `k ≥ 1` let the law with the coupling `g_k ∈ (0,∞]` and the mass `λ_k` be weak on `[R_*,R_k)`, where `R_k ≤ ∞`, and let `N_k` be lengths with `N_k/R_{g_k} → ∞` and `R_k/N_k → ∞`"
(e.fix.late). In the Ising model `b_k = -λ_k > 0`. For critical laws `R_k = ∞`. -/
structure IsLateSequence (K : StaticConstants) (ε : ℝ) (g : ℕ → ℝ≥0∞) (lam : ℕ → ℝ) (S : ℕ → ℝ≥0∞) (N : ℕ → ℝ) : Prop where
  param : ∀ k, IsFerroParam (g k) (-lam k)
  weak : ∀ k, WeakOn K ε (g k) (lam k) (lengthsFrom K.Rstar (S k))
  late : Tendsto (fun k => N k / lateLength K.Rstar ε (g k)) atTop atTop
  before : Tendsto (fun k => S k / ENNReal.ofReal (N k)) atTop (𝓝 ⊤)

/-- The measures `μ_k` converge to `ν` "against continuous functions of polynomial growth" (line 3354). The integrals converge absolutely, for `ν` and for all large `k`. -/
def ConvergesPolynomially {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : ℕ → Measure E) (ν : Measure E) : Prop :=
  ∀ F : E → ℝ, Continuous F → (∃ (A : ℝ) (p : ℕ), ∀ z, |F z| ≤ A * (1 + ‖z‖) ^ p) →
    Integrable F ν ∧ (∀ᶠ k in atTop, Integrable F (μ k)) ∧ Tendsto (fun k => ∫ z, F z ∂μ k) atTop (𝓝 (∫ z, F z ∂ν))

/-- **Proposition 10.1, Uniqueness** (`p.fix.unique`, line 3341), the functional and the two numbers. Paper: "There are a functional `W_*` on `C_c(ℝ³)`, numbers `y_*` and `g_*` … which depend only on `ε`, with the following property. …
`W_{N_k}(q) → W_*(q)`, `y_{N_k} → y_*`, `g_{N_k} → g_*` for every `q ∈ C_c(ℝ³)`."

Form. The constants `δ`, `g_w`, `R_*`, `ε_*` are those of the paper (`ForStaticConstants`). That `χ_{N_k} < ∞` and the law `E_{N_k}` exists for large `k` is asserted. -/
def FixedPointUniqueness.partFunctional.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ∀ (g : ℕ → ℝ≥0∞) (lam : ℕ → ℝ) (S : ℕ → ℝ≥0∞) (N : ℕ → ℝ), IsLateSequence K ε g lam S N →
      (∀ᶠ k in atTop, 0 < N k ∧ cutSusceptibility ε (g k) (lam k) (N k) < ⊤ ∧ LatticeLawExists ε (g k) (lam k) (cutKernel ε (N k)) 0) ∧
      (∀ q : Space → ℝ, IsCc q → Tendsto (fun k => runningW ε (g k) (lam k) (N k) q) atTop (𝓝 (fixedW ε q))) ∧
      Tendsto (fun k => runningMass ε (g k) (lam k) (N k)) atTop (𝓝 (fixedMass ε)) ∧
      Tendsto (fun k => runningCoupling ε (g k) (lam k) (N k)) atTop (𝓝 (fixedCoupling ε))

/-- **Proposition 10.1** (line 3341), the measures. Paper: "There are … a probability measure `P_*` and measures `μ_{n,*}`, `n ≥ 2`, which depend only on `ε`, … `P_{N_k} → P_*`, `μ_{n,N_k} → μ_{n,*}`, where the measures converge against
continuous functions of polynomial growth."

Form. `n = 1` is included (`μ_{1,R} = P_R/χ̄_R`). A configuration is represented with its first point at the origin, so a continuous function of polynomial growth on configurations modulo translations is a restriction of one on
`(ℝ³)^{2n}`, and conversely. -/
def FixedPointUniqueness.partShapes.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ∀ (g : ℕ → ℝ≥0∞) (lam : ℕ → ℝ) (S : ℕ → ℝ≥0∞) (N : ℕ → ℝ), IsLateSequence K ε g lam S N →
      IsProbabilityMeasure (fixedProfile ε) ∧
      ConvergesPolynomially (fun k => runningProfile ε (g k) (lam k) (N k)) (fixedProfile ε) ∧
      ∀ n : ℕ, 1 ≤ n → ConvergesPolynomially (fun k => runningShape ε (g k) (lam k) (N k) n) (fixedShape ε n)

/-- **The derivatives converge** (line 3360; a sentence without a number after Proposition 10.1). Paper: "We may apply (e.fix.unique) to all linear combinations of finitely many test functions `q_i`. So the joint laws of the variables
`⟨q_i^{N_k},φ⟩` converge, with all moments and exponential moments, and all derivatives of `W_{N_k}` at sources in `C_c(ℝ³)` converge."

Form. The derivatives of every order `ℓ ≥ 1`; their limits are those for the critical field with `g = 1`. The convergence of the exponential moments is `partFunctional` for linear combinations. -/
def FixedPointUniqueness.partDerivatives.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ∀ (g : ℕ → ℝ≥0∞) (lam : ℕ → ℝ) (S : ℕ → ℝ≥0∞) (N : ℕ → ℝ), IsLateSequence K ε g lam S N →
      ∀ l : ℕ, 1 ≤ l → ∀ (h : Space → ℝ) (q : Fin l → Space → ℝ), IsCc h → (∀ i, IsCc (q i)) →
        (∀ᶠ k in atTop, LatticeLawExists ε (g k) (lam k) (cutKernel ε (N k)) (unitSource ε (N k) h)) ∧
        Tendsto (fun k => runningWDeriv ε (g k) (lam k) (N k) h q) atTop (𝓝 (fixedWDeriv ε h q))

/-- **Proposition 10.1, Uniqueness** (`p.fix.unique`, line 3341): the three parts together. -/
def FixedPointUniqueness.Stmt : Prop :=
  FixedPointUniqueness.partFunctional.Stmt ∧ FixedPointUniqueness.partShapes.Stmt ∧ FixedPointUniqueness.partDerivatives.Stmt

/-! ### The cumulants at zero source -/

/-- **The derivatives at zero source** (e.fix.zero, line 3420, and the sentence after it; a display without a statement, used in the proofs of 10.1 and 10.5). Paper: "`d^{2n}W_R(0) = (-1)^{n-1} χ̄_R^{2n} μ_{n,R}`, except that on the lattice the
integral over `a` in (e.fix.form) is a sum over `R⁻¹ℤ³` with the weight `R⁻³`. By the midpoint rule this changes the norm by at most `C_n R⁻² ‖μ_{n,R}‖₁`."

Form. For every law with `χ_R < ∞`, `n ≥ 1` and `R ≥ 1`. The first part is the exact identity on the lattice, for functions `q_i` with compact support. In the second part the factor `χ̄_R^{2n}` of the identity is kept. -/
def ZeroSourceForm.Stmt : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), 0 ≤ ε → ε ≤ 1 / 10 → IsFerroParam g (-lam) → 1 ≤ R → cutSusceptibility ε g lam R < ⊤ →
    (∀ q : Fin (2 * n) → Space → ℝ, (∀ i, HasCompactSupport (q i)) →
      runningWDeriv ε g lam R 0 q = (-1) ^ (n - 1) * scaledChi ε g lam R ^ (2 * n) *
        ∫ z, R ^ (-3 : ℝ) * ∑' x : Site, ∏ i, q i (scaledSite R x + z i) ∂runningShape ε g lam R n) ∧
    formNorm (fun _ q => runningWDeriv ε g lam R 0 q -
        (-1) ^ (n - 1) * scaledChi ε g lam R ^ (2 * n) * ∫ z, (∫ a : Space, ∏ i, q i (a + z i)) ∂runningShape ε g lam R n : SourceForm (2 * n)) ≤
      ENNReal.ofReal (C * R ^ (-2 : ℝ) * scaledChi ε g lam R ^ (2 * n)) * configNormOne (runningShape ε g lam R n)

/-- **The cumulants of the fixed point** (e.fix.cumulants, line 3386; the second sentence of Lemma 10.3, a statement of its own because its proof is Step 3 of the proof of Proposition 10.1, line 3536). Paper: "For `n ≥ 1` and
`q₁,…,q_{2n} ∈ C_c(ℝ³)`, `d^{2n}W_*(0)[q₁,…,q_{2n}] = (-1)^{n-1} χ̄_*^{2n} ∫ ∫_{ℝ³} ∏_i q_i(a + z_i) da dμ_{n,*}(z)`."

Form. The derivative is the limit of `d^{2n}W_R(0)` for the critical field, and this limit exists for every `g`; both are asserted. -/
def FixedPointCumulants.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ n : ℕ, 1 ≤ n → ∀ q : Fin (2 * n) → Space → ℝ, (∀ i, IsCc (q i)) →
    (∀ g : ℝ≥0∞, 0 < g → Tendsto (fun R : ℝ => runningWDeriv ε g (criticalMass ε g) R 0 q) atTop (𝓝 (fixedWDeriv ε 0 q))) ∧
    fixedWDeriv ε 0 q = (-1) ^ (n - 1) * (fixedMass ε / cutMass ε 1) ^ (2 * n) * ∫ z, (∫ a : Space, ∏ i, q i (a + z i)) ∂fixedShape ε n

/-- **The data of the fixed point** (lines 3341, 3384, 3396 and 3403; sentences without a number). Paper: "`P_*` is a probability measure", "`μ_{1,*} := P_*/χ̄_*`", "By Theorem A, `1 ≤ y_* ≤ 1 + Cε` and `g_* = 2π²ε/9 + O(ε²)`", "The total mass of
`μ_{2,*}` is `6g_* > 0`".

Form. All moments of `P_*` and `μ_{n,*}` are finite, and `μ_{n,*}` is carried by the configurations with the first point at the origin; this follows from the convergence in Proposition 10.1 and is stated for the later sections. -/
def FixedPointData.Stmt : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (1 ≤ fixedMass ε ∧ fixedMass ε ≤ 1 + C * ε) ∧ |fixedCoupling ε - 2 * Real.pi ^ 2 / 9 * ε| ≤ C * ε ^ 2 ∧ 0 < fixedCoupling ε ∧
    IsProbabilityMeasure (fixedProfile ε) ∧
    (∀ k : ℕ, ∫⁻ z, ENNReal.ofReal (‖z‖ ^ k) ∂fixedProfile ε < ⊤) ∧
    (∀ n k : ℕ, 1 ≤ n → ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ k) ∂fixedShape ε n < ⊤) ∧
    (∀ (n : ℕ) (hn : 0 < 2 * n), ∀ᵐ z ∂fixedShape ε n, z ⟨0, hn⟩ = 0) ∧
    fixedShape ε 1 = ENNReal.ofReal (fixedMass ε / cutMass ε 1)⁻¹ • (fixedProfile ε).map displacementConfig ∧
    fixedShape ε 2 Set.univ = ENNReal.ofReal (6 * fixedCoupling ε)

/-! ### Lemma 10.3 -/

/-- **Lemma 10.3, The fixed point** (`l.fix.limits`, line 3382), the invariance. Paper: "The functional `W_*` is invariant under translations and orthogonal transformations of `ℝ³`." It is a functional on `C_c(ℝ³)`. -/
def FixedPointLimits.partInvariance.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ q : Space → ℝ, IsCc q →
    (∀ v : Space, fixedW ε (fun x => q (x - v)) = fixedW ε q) ∧ ∀ O : Space ≃ₗᵢ[ℝ] Space, fixedW ε (fun x => q (O x)) = fixedW ε q

/-- `ρ_* = (α y_* χ̄_*²/2) |𝒞μ_{2,*}|`, the number (e.flow.rho) of the fixed point in the form (e.flow.loopmass), with `k` in place of `k_R` (line 3389). -/
def fixedLoop (ε : ℝ) : ℝ :=
  alphaExp ε * fixedMass ε * (fixedMass ε / cutMass ε 1) ^ 2 / 2 * ∫ z, spaceHeatKernel 1 (z 2 - z 3) ∂(fixedShape ε 2 : Measure (Fin 4 → Space))

/-- `f ∈ C¹` "such that `f` and `∇f` grow at most polynomially" (line 1795). -/
def IsPolynomialC1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∃ (A : ℝ) (p : ℕ), ∀ z, |f z| + ‖fderiv ℝ f z‖ ≤ A * (1 + ‖z‖) ^ p

/-- **Lemma 10.3** (line 3389), the stationary equations. Paper: "The data `y_*`, `P_*`, `μ_{n,*}` solve (e.flow.y) and (e.flow.dot), with the dots from Lemma 7.3, if `K` stands in place of `K_R` and zero in place of the derivatives `R ∂_R`."

Form. With `χ̄_* = y_*/d₁` and `ρ_* = fixedLoop ε`, the three equations are
* `0 = α y_* (y_* - 1) - ρ_* y_*`;
* `0 = ∫ f dṖ_* - ∫ z·∇f dP_*`, with `Ṗ_* = α y_* (P_* * K * P_* - P_*) + ρ_* P_* - (α y_* χ̄_*²/2) 𝒞μ_{2,*}`, for `f ∈ C¹(ℝ³)` such that `f` and `∇f` grow at most polynomially. (`η_*` is written out.) A configuration of two points has the
  variable `z₂ - z₁`;
* `0 = ∫ f dμ̇_{n,*} - ∫ ∑_i z_i·∇_i f dμ_{n,*}` for `n ≥ 2`, with (e.flow.mun): the jumps, by `P_* * K`; the factor `-(3(n-1) - nα - 2nρ_*)`; the joins of `μ_{r,*}` and `μ_{n+1-r,*}` over the sets `B` with `2r - 1` elements,
  `2 ≤ r ≤ n-1`, that is, `|B|` odd and `3 ≤ |B| ≤ 2n-3`; and the contact of `μ_{n+1,*}`. Here `f` is a function of configurations modulo translations.
All integrals converge absolutely, since all moments of the measures are finite (`FixedPointData.Stmt`) and `k` is bounded. -/
def FixedPointLimits.partStationary.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    let y : ℝ := fixedMass ε
    let χ : ℝ := fixedMass ε / cutMass ε 1
    let ρ : ℝ := fixedLoop ε
    let P : Measure Space := fixedProfile ε
    alphaExp ε * y * (y - 1) - ρ * y = 0 ∧
    (∀ f : Space → ℝ, IsPolynomialC1 f →
      alphaExp ε * y * ((∫ z, f z ∂(P.conv heatLaw).conv P) - ∫ z, f z ∂P) + ρ * (∫ z, f z ∂P) -
        alphaExp ε * y * χ ^ 2 / 2 * (∫ z, f (z 1 - z 0) ∂configTrace (spaceHeatKernel 1) (m := 2) (fixedShape ε 2)) - ∫ z, fderiv ℝ f z z ∂P = 0) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ f : (Fin (2 * n) → Space) → ℝ, IsPolynomialC1 f → (∀ (z : Fin (2 * n) → Space) (c : Space), f (fun i => z i + c) = f z) →
      alphaExp ε * y * ∑ i, ((∫ z, ∫ v, f (z + Pi.single i v) ∂P.conv heatLaw ∂fixedShape ε n) - ∫ z, f z ∂fixedShape ε n) -
        (3 * ((n : ℝ) - 1) - n * alphaExp ε - 2 * n * ρ) * (∫ z, f z ∂fixedShape ε n) +
        alphaExp ε * y * χ / 2 *
          (∑ B : Finset (Fin (2 * n)) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3,
              (∫ z, f z ∂measureJoin heatLaw B (fixedShape ε ((#B + 1) / 2)) (fixedShape ε (n + 1 - (#B + 1) / 2))) -
            ∫ z, f z ∂configTrace (spaceHeatKernel 1) (m := 2 * n) (fixedShape ε (n + 1))) -
        ∫ z, fderiv ℝ f z z ∂fixedShape ε n = 0

/-- **Lemma 10.3** (e.fix.lipschitz, line 3391), the dependence on the source. Paper: "If `0 ≤ q ∈ C_c(ℝ³)` and if `h, h'` are continuous with at most linear growth, then
`|dW_*(h)[q] - dW_*(h')[q]| ≤ d²W_*(0)[q, |h - h'|]`."

Form. The function `|h - h'|` has no compact support, so the right side is `χ̄_* ∫ ∫ q(a) |h - h'|(a + z) da dP_*(z)`, the formula (e.fix.cumulants) for `n = 1`, whose integrals converge absolutely for functions of linear growth. (The limit
that defines `fixedWDeriv` would contain a pairing with a source that is not absolutely convergent.) That `dW_*(h)[q]` exists for these `h` and all `q ∈ C_c(ℝ³)`, as the limit of `dW_R(h)[q]` for the critical field with any `g`, is part
of the proof (line 3544) and is asserted, with the existence of the laws. -/
def FixedPointLimits.partLipschitz.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ h : Space → ℝ, Continuous h → (∃ A : ℝ, ∀ z, |h z| ≤ A * (1 + ‖z‖)) → ∀ g : ℝ≥0∞, 0 < g →
      (∀ R : ℝ, 0 < R → LatticeLawExists ε g (criticalMass ε g) (cutKernel ε R) (unitSource ε R h)) ∧
      ∀ q : Space → ℝ, IsCc q → Tendsto (fun R : ℝ => runningWDeriv ε g (criticalMass ε g) R h ![q]) atTop (𝓝 (fixedWDeriv ε h ![q]))) ∧
    ∀ h h' : Space → ℝ, Continuous h → Continuous h' → (∃ A : ℝ, ∀ z, |h z| + |h' z| ≤ A * (1 + ‖z‖)) → ∀ q : Space → ℝ, IsCc q → (∀ z, 0 ≤ q z) →
      Integrable (fun p : Space × Space => q p.2 * |h (p.2 + p.1) - h' (p.2 + p.1)|) ((fixedProfile ε).prod volume) ∧
      |fixedWDeriv ε h ![q] - fixedWDeriv ε h' ![q]| ≤ fixedMass ε / cutMass ε 1 * ∫ z, (∫ a : Space, q a * |h (a + z) - h' (a + z)|) ∂fixedProfile ε

/-- **Lemma 10.3, The fixed point** (`l.fix.limits`, line 3382): all parts together. -/
def FixedPointLimits.Stmt : Prop :=
  FixedPointLimits.partInvariance.Stmt ∧ FixedPointCumulants.Stmt ∧ FixedPointLimits.partStationary.Stmt ∧ FixedPointLimits.partLipschitz.Stmt

/-! ### The functional near zero -/

/-- **The functional of the fixed point near zero** (unnumbered; the derivatives `fixedWDeriv` at the source `0` are the derivatives of `fixedW`, as the statement of Theorem C uses them). For `q ∈ C_c²` the function `t ↦ W_*(tq)` is even and has the
expansion of order four with the second and fourth derivatives. -/
def FixedPointTaylor.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ q : Space → ℝ, IsC2c q → ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |fixedW ε (t • q) - (t ^ 2 / 2 * fixedWDeriv ε 0 (fun _ : Fin (2 * 1) => q) +
      t ^ 4 / 24 * fixedWDeriv ε 0 (fun _ : Fin (2 * 2) => q))| ≤ M * t ^ 6

/-! ### Checks -/

/-- For `a = 1` the test functions of Proposition 10.2 are the unit tests. -/
theorem isLocalTest_one_iff {x : Space} {q : Space → ℝ} : IsLocalTest 1 x q ↔ IsUnitTest x q :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

end Phi44Eps
