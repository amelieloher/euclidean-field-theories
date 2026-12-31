module

public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Defs.S7.WeakRegion
public import Mathlib.LinearAlgebra.AffineSpace.Slope

/-!
# The start, the equation of the coupling, and Theorem 7.8

Paper `paper/phi44eps.tex`, lines 1890–1985 (Lemma 7.5), 2010–2050 (Proposition 7.7), 2053–2085 (Theorem 7.8), 2088–2230 (Lemmas 7.9 to 7.11).

Order of the constants (lines 2077–2085 and 2237–2253): an absolute number `θ₀`; for a start `r₀ ≥ 1` the constants `C_w, C_k, C_{n,k}` (Lemma 7.11); for `C_w` the length `r₂` and the constants of Proposition 7.7; the
absolute length `r₁ ≥ r₂`; then `δ`; `g_w`; `R_*`; `ε_*`. "For all sufficiently large" and "for all sufficiently small" are `∀ᶠ … in atTop` and `∀ᶠ … in 𝓝[>] 0`, see `Constants.lean`.
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### A fixed length -/

/-- **The mass and the susceptibility** (e.flow.mass, lines 1908–1911; a display without a number, used in Sections 7, 8 and 13). Paper: "For all `g < ∞` and all `R` with `χ_R < ∞` … `λ + d_R + g G_R(0) ≤ 1/χ_R ≤ λ + d_R + 3g G_R(0)`." -/
def MassComparison.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → g < ⊤ → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    LatticeLawExists ε g lam (cutKernel ε R) 0 ∧ 0 < cutChi ε g lam R ∧
    lam + cutMass ε R + g.toReal * twoPoint (cutLaw ε g lam R 0) 0 ≤ 1 / cutChi ε g lam R ∧
    1 / cutChi ε g lam R ≤ lam + cutMass ε R + 3 * g.toReal * twoPoint (cutLaw ε g lam R 0) 0

/-- **The cumulants of one spin with a weak quartic term** (e.flow.onespin, line 1951; intermediate statement for Lemma 7.5). Paper: for the density `exp(-λ̄φ²/2 - gφ⁴/4)`, with `λ̄` between two positive constants,
"`v_n = O(g^{n-1})`, `v₂ = 6g v₁⁴ + O(g²)`, `v₃ = 360 g² v₁⁷ + O(g³)`", where `v_n` is the cumulant of order `2n` times `(-1)^{n-1}`.

Form. For `0 < g ≤ 1`; the constant depends only on the two bounds of `λ̄` and on `n`. The spin is the ferromagnet on a set with one element with the matrix `-λ̄`. -/
def OneSpinCumulants.Stmt : Prop :=
  ∀ a A : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ mbar ∈ Set.Icc a A, ∀ g ∈ Set.Ioc (0 : ℝ) 1,
    let μ : Measure (Unit → ℝ) := ferroLaw (ENNReal.ofReal g) 0 (fun _ _ => -mbar) 0
    let v : ℕ → ℝ := fun k => signedCumulant μ fun _ : Fin (2 * k) => ()
    HasExpMoments μ ∧ |v n| ≤ C * g ^ (n - 1) ∧ |v 2 - 6 * g * v 1 ^ 4| ≤ C * g ^ 2 ∧ |v 3 - 360 * g ^ 2 * v 1 ^ 7| ≤ C * g ^ 3

/-- **Lemma 7.5, A fixed length** (`l.flow.start`, line 1920). Paper: "For all `R₀ ≥ 1` and `n ≥ 1` there are `c > 0` and `C`, which depend only on `R₀` and `n`, such that the following holds for `0 ≤ ε ≤ 1/10`, `0 < g ≤ ∞` and every mass
with `|y_{R₀} - 1| ≤ 1/10`. At the length `R₀`: `c min(g,1) ≤ g_{R₀} ≤ C min(g,1)`; `∑_{x₂,…,x_{2n}} V_n(0,x₂,…,x_{2n}) e^{c max_i |x_i|} ≤ C min(g,1)^{n-1}`; `‖E_{4,R₀}‖_Lip ≤ C min(g,1)²`, `‖E_{6,R₀}‖_BL ≤ C min(g,1)³`."

Form. The sum is in `[0,∞]` (its terms are nonnegative), so its convergence is asserted. That `χ_{R₀} < ∞` is understood in the paper; in Lean it follows from `|y_{R₀} - 1| ≤ 1/10`, since the real number `χ_R` is `0` if the
susceptibility is infinite. It is listed for clarity. -/
def FixedLengthBounds.Stmt : Prop :=
  ∀ R₀ : ℝ, 1 ≤ R₀ → ∀ n : ℕ, 1 ≤ n → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), IsFlowParam ε g lam →
    cutSusceptibility ε g lam R₀ < ⊤ → |runningMass ε g lam R₀ - 1| ≤ 1 / 10 →
      c * (min g 1).toReal ≤ runningCoupling ε g lam R₀ ∧ runningCoupling ε g lam R₀ ≤ C * (min g 1).toReal ∧
      ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (signedCumulant (cutLaw ε g lam R₀ 0) x.1 * Real.exp (c * familyNorm x.1)) ≤
        ENNReal.ofReal (C * (min g 1).toReal ^ (n - 1)) ∧
      lipNorm R₀ (quarticRemainder ε g lam R₀ : (Fin 4 → Site) → ℝ) ≤ ENNReal.ofReal (C * (min g 1).toReal ^ 2) ∧
      blNorm R₀ (sexticRemainder ε g lam R₀) ≤ ENNReal.ofReal (C * (min g 1).toReal ^ 3)

/-! ### The equation of the coupling -/

/-- **The size of the loops** (e.flow.loops, line 2014; a display without a number). Paper: "For `R ≥ 1` the kernel `k_R` is bounded, and its Lipschitz constant is bounded. So `0 ≤ ρ_R ≤ C g_R` and
`0 ≤ σ_R ≤ C |μ_{3,R}|/g_R` if `|y_R - 1| ≤ 1/10`." -/
def LoopBounds.Stmt : Prop :=
  ∃ C : ℝ, ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 1 ≤ R → cutSusceptibility ε g lam R < ⊤ → |runningMass ε g lam R - 1| ≤ 1 / 10 →
    ShapeSeriesConverge ε g lam R ∧
    0 ≤ massLoop ε g lam R ∧ massLoop ε g lam R ≤ C * runningCoupling ε g lam R ∧
    0 ≤ couplingLoop ε g lam R ∧
    couplingLoop ε g lam R ≤ C * shapeMass (shapeWeight ε g lam R : (Fin 6 → Site) → ℝ) / runningCoupling ε g lam R

/-- **Proposition 7.7, The equation of the coupling** (`p.flow.quartic`, line 2017), the identity. Paper: `β_R := 18α R^{-ε} d_R ∑ₓ K_R(x) (G_R*G_R*G_R)(x) = 18α y_R χ̄_R² ∫ k_R dP_R^{*3}` and
`R ∂_R g_R = ε g_R - β_R g_R² + e_R`, "where, for every law with `χ_R < ∞`," `e_R` is (e.flow.error).

Form. `runningBeta` is the first formula for `β_R`; the statement contains the convergence of its series and the second formula. The equation holds with the literal `e_R` (`couplingError`) at every length with `χ_R < ∞`: this is what the
proof gives and what Section 10 uses (line 3741). -/
def CouplingEquation.partIdentity.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    ShapeSeriesConverge ε g lam R ∧
    Summable (fun x : Site × Site × Site => smoothingKernel R x.1 *
      (twoPoint (cutLaw ε g lam R 0) x.2.1 * twoPoint (cutLaw ε g lam R 0) x.2.2 * twoPoint (cutLaw ε g lam R 0) (x.1 - x.2.1 - x.2.2))) ∧
    runningBeta ε g lam R = 18 * alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 *
      ∑' x : Site, R ^ 3 * smoothingKernel R x *
        siteConv (siteConv (profileWeight ε g lam R) (profileWeight ε g lam R)) (profileWeight ε g lam R) x ∧
    HasDerivAt (runningCoupling ε g lam)
      (R⁻¹ * (ε * runningCoupling ε g lam R - runningBeta ε g lam R * runningCoupling ε g lam R ^ 2 + couplingError ε g lam R)) R

/-- **Proposition 7.7** (line 2017), the bounds. Paper: "There is an absolute length `r₂ ≥ 1` such that the following holds at every length `R ≥ r₂` at which the law is weak: `c ≤ β_R ≤ C`, `0 ≤ ρ_R ≤ C g_R`, `0 ≤ σ_R ≤ C g_R` and …
`|e_R| ≤ C g_R³`."

Form. `r₂`, `c`, `C` depend on `C_w` only: "The constants of Proposition 7.7 do not depend on the numbers `δ` and `g_w` in Definition 7.6" (line 2247). -/
def CouplingEquation.partBounds.Stmt : Prop :=
  ∀ Cw : ℝ, ∃ r₂ ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ K : StaticConstants, K.Cw = Cw → 0 < K.δ → K.δ ≤ 1 / 10 → 0 < K.gw →
    ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → r₂ ≤ R → IsWeak K ε g lam R →
      0 < runningCoupling ε g lam R ∧
      c ≤ runningBeta ε g lam R ∧ runningBeta ε g lam R ≤ C ∧
      0 ≤ massLoop ε g lam R ∧ massLoop ε g lam R ≤ C * runningCoupling ε g lam R ∧
      0 ≤ couplingLoop ε g lam R ∧ couplingLoop ε g lam R ≤ C * runningCoupling ε g lam R ∧
      |couplingError ε g lam R| ≤ C * runningCoupling ε g lam R ^ 3

/-! ### Contraction -/

/-- The upper right derivative of `u` at `R` is at most `c`: `limsup_{t ↓ 0} (u(R+t) - u(R))/t ≤ c` (line 2099). -/
def UpperRightDerivLE (u : ℝ → ℝ) (R c : ℝ) : Prop := ∀ c' > c, ∀ᶠ r in 𝓝[>] R, slope u R r < c'

/-- A derivative is an upper right derivative. -/
theorem HasDerivAt.upperRightDerivLE {u : ℝ → ℝ} {R c : ℝ} (h : HasDerivAt u c R) : UpperRightDerivLE u R c := by
  intro c' hc
  have h1 : Tendsto (slope u R) (𝓝[>] R) (𝓝 c) := (hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  exact h1.eventually (gt_mem_nhds hc)

/-- **Lemma 7.9, Comparison** (`l.flow.compare`, line 2092). Paper: "Let `a > 0`, `b ≥ 0` and `C₁ ≥ 1`, and let `u ≥ 0` and `w > 0` be continuous on `[r₁,R₁]` with `R ∂_R⁺ u ≤ -au + bw` and `w(r) ≤ C₁ (R/r)^{a/2} w(R)` (`r₁ ≤ r ≤ R ≤ R₁`), where
`∂_R⁺` is the upper right derivative. Then, for `r₁ ≤ R ≤ R₁`, `u(R)/w(R) ≤ C₁ ((r₁/R)^{a/2} u(r₁)/w(r₁) + 2b/a)`."

Form. `r₁ > 0`, since it is a length. The differential inequality is assumed on `[r₁,R₁)`: at `R₁` the function has no right derivative. -/
def FlowComparison.Stmt : Prop :=
  ∀ (a b C₁ r₁ R₁ : ℝ) (u w : ℝ → ℝ), 0 < a → 0 ≤ b → 1 ≤ C₁ → 0 < r₁ →
    ContinuousOn u (Set.Icc r₁ R₁) → ContinuousOn w (Set.Icc r₁ R₁) → (∀ R ∈ Set.Icc r₁ R₁, 0 ≤ u R ∧ 0 < w R) →
    (∀ R ∈ Set.Ico r₁ R₁, UpperRightDerivLE u R (R⁻¹ * (-a * u R + b * w R))) →
    (∀ r R : ℝ, r₁ ≤ r → r ≤ R → R ≤ R₁ → w r ≤ C₁ * (R / r) ^ (a / 2) * w R) →
      ∀ R ∈ Set.Icc r₁ R₁, u R / w R ≤ C₁ * ((r₁ / R) ^ (a / 2) * (u r₁ / w r₁) + 2 * b / a)

/-- **Lemma 7.10, The norms of the remainders** (`l.flow.norms`, line 2119). Paper: "Let `χ_R < ∞`. Then `R ∂_R⁺ ‖E_{4,R}‖_Lip ≤ -(1 - ε - 4ρ_R) ‖E_{4,R}‖_Lip + ‖F_{4,R}‖_Lip` and
`R ∂_R⁺ ‖E_{6,R}‖_BL ≤ -(6 - 3α - 6ρ_R) ‖E_{6,R}‖_BL + ‖F_{6,R}‖_BL`."

Form. The norms are finite, so they are read as real numbers; for the first one this contains that the total masses of `E_{4,R}` and `F_{4,R}` are zero. The norms are continuous in `R`; this is the last sentence of the proof (line 2143), and
Lemma 7.9 needs it. -/
def RemainderNorms.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    let N₄ : ℝ → ℝ≥0∞ := fun r => lipNorm r (quarticRemainder ε g lam r : (Fin 4 → Site) → ℝ)
    let N₆ : ℝ → ℝ≥0∞ := fun r => blNorm r (sexticRemainder ε g lam r)
    N₄ R < ⊤ ∧ N₆ R < ⊤ ∧ lipNorm R (quarticForcing ε g lam R) < ⊤ ∧ blNorm R (sexticForcing ε g lam R) < ⊤ ∧
    ContinuousAt (fun r => (N₄ r).toReal) R ∧ ContinuousAt (fun r => (N₆ r).toReal) R ∧
    UpperRightDerivLE (fun r => (N₄ r).toReal) R
      (R⁻¹ * (-(1 - ε - 4 * massLoop ε g lam R) * (N₄ R).toReal + (lipNorm R (quarticForcing ε g lam R)).toReal)) ∧
    UpperRightDerivLE (fun r => (N₆ r).toReal) R
      (R⁻¹ * (-(6 - 3 * alphaExp ε - 6 * massLoop ε g lam R) * (N₆ R).toReal + (blNorm R (sexticForcing ε g lam R)).toReal))

/-- **Lemma 7.11, Bounds by the present coupling** (`l.flow.bounds`, line 2152), with (e.flow.theta), line 2149. Paper: "there is an absolute number `θ₀ ∈ (0,1]` such that `ρ_R ≤ 1/100` if `R ≥ 1`, `|y_R - 1| ≤ 1/10` and `g_R ≤ θ₀`." "Let `r₀ ≥ 1`. There are
constants `C_w`, `C_k` and `C_{n,k}`, which depend only on `r₀` and on `k` and `n`, such that the bounds (e.flow.weak), (e.flow.weakshape) and (e.flow.moments) hold at the length `R₁ ≥ r₀` if `0 ≤ ε ≤ 1/10`, `0 < g ≤ ∞` and `χ_R < ∞`,
`|y_R - 1| ≤ 1/10`, `g_R ≤ θ₀` for all `R ∈ [r₀,R₁]`."

Form. The number `θ₀` of (e.flow.theta) is the one of the lemma, so both are in one statement; `θ₀` is chosen before `r₀`. -/
def BoundsByCoupling.Stmt : Prop :=
  ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 ∧
    (∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 1 ≤ R → cutSusceptibility ε g lam R < ⊤ → |runningMass ε g lam R - 1| ≤ 1 / 10 →
      runningCoupling ε g lam R ≤ θ₀ → massLoop ε g lam R ≤ 1 / 100) ∧
    ∀ r₀ : ℝ, 1 ≤ r₀ → ∃ (Cw : ℝ) (Ck : ℕ → ℝ) (Cnk : ℕ → ℕ → ℝ), ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R₁ : ℝ), IsFlowParam ε g lam → r₀ ≤ R₁ →
      InStrip (1 / 10) ε g lam (Set.Icc r₀ R₁) → (∀ R ∈ Set.Icc r₀ R₁, runningCoupling ε g lam R ≤ θ₀) →
        WeakBounds Cw ε g lam R₁ ∧ MomentBounds Ck Cnk ε g lam R₁

/-! ### Theorem 7.8 -/

/-- **Theorem 7.8, The weak region is left only through `y_R`** (`t.weak`, line 2053). Paper: "For every `0 < δ ≤ 1/10` there is `g_δ > 0`, and for every `0 < g_w ≤ g_δ` and every sufficiently large `R_*` there is `ε_* > 0`, such that the following holds for
`0 ≤ ε < ε_*`, `0 < g ≤ ∞` and every `λ ∈ ℝ` (every `b > 0` in the Ising model). Let `R₁ ≥ R_*`, and suppose that `χ_R < ∞` and `|y_R - 1| ≤ δ` for all `R ∈ [R_*,R₁]`. Then the law is weak at every length `R ∈ [R_*,R₁]`. Moreover, for these `R`:
(i) for all `k ≥ 0` and `n ≥ 2` (e.flow.moments). (ii) At the length `R_*` we have `c min(g,1) ≤ g_{R_*} ≤ C min(g,1)`, where `c` depends on `R_*`. (iii) If `|y_R - 1| = δ`, then `(y_R - 1) R ∂_R y_R > 0`. (iv) There is an absolute length `r₁ ∈ [r₂,R_*]`, with `r₂` from
Proposition 7.7 and the same for all `δ` and `g_w`, such that `|y_R - 1| ≤ 1/10`, `g_R ≤ 1`, `ρ_R + σ_R ≤ 1/100` for all `R ∈ [r₁,R₁]`."

Form.
* The order is that of lines 2081–2085: `C_w`, `r₁`, `C_k`, `C_{n,k}`, `C`; `δ`; `g_w`; `R_*`; `ε_*`. The constant `c` of (ii) stands after `R_*`.
* The theorem holds for every sufficiently large `C_w`, not only for the one that its proof fixes: the weak region increases with `C_w`, and `r₂`, `r₁`, `g_δ` and `ε_*` may depend on `C_w`.
* (iv) holds for every sufficiently large `r₁`; so `r₁` is at least the length `r₂` of Proposition 7.7 for the same `C_w`, whichever is taken there, and `r₁` is one parameter, not a new witness in every statement.
* `δ` ranges over all of `(0,1/10]`; "there is `g_δ`, for every `g_w ≤ g_δ`" is `∀ᶠ g_w in 𝓝[>] 0`.
* In (iv) `χ_R < ∞` is asserted for the lengths in `[r₁,R_*)` as well (line 2256). -/
def WeakRegionTheorem.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∀ᶠ r₁ : ℝ in atTop, ∃ (Ck : ℕ → ℝ) (Cnk : ℕ → ℕ → ℝ) (C : ℝ),
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → ∀ᶠ gw in 𝓝[>] (0 : ℝ), ∀ᶠ Rstar in atTop, r₁ ≤ Rstar ∧ ∃ c > (0 : ℝ), ∃ εstar > (0 : ℝ),
      ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R₁ : ℝ, Rstar ≤ R₁ →
        InStrip δ ε g lam (Set.Icc Rstar R₁) →
          WeakOn ⟨Cw, δ, gw, Rstar⟩ ε g lam (Set.Icc Rstar R₁) ∧
          (∀ R ∈ Set.Icc Rstar R₁, MomentBounds Ck Cnk ε g lam R) ∧
          (c * (min g 1).toReal ≤ runningCoupling ε g lam Rstar ∧ runningCoupling ε g lam Rstar ≤ C * (min g 1).toReal) ∧
          (∀ R ∈ Set.Icc Rstar R₁, |runningMass ε g lam R - 1| = δ →
            ∃ y' : ℝ, HasDerivAt (runningMass ε g lam) y' R ∧ 0 < (runningMass ε g lam R - 1) * (R * y')) ∧
          InStrip (1 / 10) ε g lam (Set.Icc r₁ R₁) ∧
          ∀ R ∈ Set.Icc r₁ R₁, runningCoupling ε g lam R ≤ 1 ∧ massLoop ε g lam R + couplingLoop ε g lam R ≤ 1 / 100

/-- Theorem 7.8 in the form in which Sections 8 to 20 use it: for the constants of the paper, a law in the strip on `[R_*,R₁]` is weak there. -/
theorem weakOn_of_inStrip (h : WeakRegionTheorem.Stmt) :
    ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
      ∀ R₁ : ℝ, InStrip K.δ ε g lam (Set.Icc K.Rstar R₁) → WeakOn K ε g lam (Set.Icc K.Rstar R₁) := by
  filter_upwards [h] with Cw h1
  obtain ⟨r₁, Ck, Cnk, C, h2⟩ := h1.exists
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)] with δ hδ
  filter_upwards [h2 δ hδ.1 hδ.2] with gw h3
  filter_upwards [h3] with Rstar h4
  obtain ⟨-, c, -, εstar, hε, h5⟩ := h4
  refine ⟨εstar, hε, fun ε h0 h1 g lam hg R₁ hs => ?_⟩
  by_cases hR : Rstar ≤ R₁
  · exact (h5 ε h0 h1 g lam hg R₁ hR hs).1
  · intro R hR'
    exact absurd (hR'.1.trans hR'.2) hR

end Phi44Eps
