module

public import Phi44Eps.Defs.Core.FreeState
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Running quantities

Paper `paper/phi44eps.tex`, lines 208–247, 288–293, 1782–1790, 2022, 3105–3113, 3322–3324, 3409–3425.

All are functions of `(ε, g, lam, R)` with an arbitrary mass `lam`; the critical field is `lam = criticalMass ε g`. They have the paper's meaning if `0 ≤ ε < 1`,
`0 < g`, `0 < R`, `LatticeLawExists ε g lam (cutKernel ε R) 0`, `χ_R < ∞`, and `lam < 0` if `g = ⊤` (the paper's `b > 0`). Then `χ_R > 0`, and all cumulant sums converge absolutely (Lemma `l.ferro.test`(ii)). For `g = ⊤` and
`0 ≤ lam` the field is `0` and `χ_R = 0`: every statement with an arbitrary mass has the hypothesis `g = ⊤ → lam < 0`.

* `cutChi` is the real number `χ_R`; `runningMass` is `y_R`, `runningCoupling` is `g_R`, `scaledChi` is `χ̄_R = R^{-α}χ_R`, `runningBeta` is `β_R` (e.flow.beta).
* `runningProfile` is the probability measure `P_R` on `ℝ³`.
* `runningShape ε g lam R n` is `μ_{n,R}`. A configuration of `m` labelled points modulo translations is represented by its representative with the first point at the
  origin: `[z₁,…,z_m] ↦ (0, z₂-z₁, …, z_m-z₁)` is a homeomorphism onto `{z : Fin m → ℝ³ | z₁ = 0}`. So `μ_{n,R}` is a measure on `Fin (2n) → ℝ³` carried by this set, a
  function `f` of configurations is a translation invariant function of `z ∈ (ℝ³)^{2n}`, and two measures of this kind are equal if and only if they are equal modulo
  translations. For the forms `μ[q₁,…,q_ℓ] = ∫∫ ∏ q_i(a+z_i) da dμ(z)` of line 3411 the integrand is translation invariant, so they are read from this representative
  directly. An operation that moves or removes the first point is followed by `pinConfig`. A supremum over functions of configurations (the norms (e.flow.norms), line 1916)
  runs over translation invariant `f`, that is, `f (fun i => z i + a) = f z` for all `z` and `a`.
* `lateLength Rstar ε g` is `R_g` (e.Rg) with `C₀ = 3` (line 3425); `lateLengthWith C₀` allows another constant (`R_g'` has `C₀ = 2`). For `0 < ε`, `0 < g`, `0 < R_*`.
* `unitSource ε R f` is `f^R(x) = R^{-(3+α)/2} f(x/R)` (lines 3087, 3333); `runningW` is `W_R` (e.thm.WR) and `runningWDeriv` its derivatives `d^ℓW_R(h)[q₁,…,q_ℓ]`, `ℓ ≥ 1`
  (e.src.dW, line 3111), the joint cumulants under `E_{R,h^R}`. `runningW` is read for `f` with compact support, where the pairing is a finite sum, and
  `LatticeLawExists` at the source `0`, which makes the exponential integrable; `runningWDeriv` also for `h` of polynomial growth.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-- The point configuration `(z_i - z₁)_i`, the representative modulo translations with its first point at the origin. -/
def pinConfig {m : ℕ} [NeZero m] (z : Fin m → Space) : Fin m → Space := fun i => z i - z 0

section

variable (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ)

/-- `χ_R` as a real number; the paper's number if `cutSusceptibility ε g lam R < ⊤`. -/
def cutChi : ℝ := (cutSusceptibility ε g lam R).toReal

/-- `χ̄_R = R^{-α} χ_R = y_R/d₁` (line 1789). -/
def scaledChi : ℝ := R ^ (-alphaExp ε) * cutChi ε g lam R

/-- The running mass `y_R = d_R χ_R` (e.yR, line 213). If `χ_R = ∞`, the value is `0`, not `∞`: a statement with a hypothesis `y_R ≤ a` or `y_R < a` also has the hypothesis
`cutSusceptibility ε g lam R < ⊤`, also where the paper leaves it implicit (line 2446). -/
def runningMass : ℝ := cutMass ε R * cutChi ε g lam R

/-- The running coupling `g_R = -R^ε/(6 χ_R⁴) ∑_{x₂,x₃,x₄} cum_R(φ(0),φ(x₂),φ(x₃),φ(x₄))` (e.gR, line 218). -/
def runningCoupling : ℝ :=
  -(R ^ ε / (6 * cutChi ε g lam R ^ 4)) *
    ∑' x : PinnedFamily Site 4, jointCumulant (cutLaw ε g lam R 0) fun i φ => φ (x.1 i)

/-- The probability measure `P_R` on `ℝ³` that gives the point `x/R` the weight `G_R(x)/χ_R` (line 228). -/
def runningProfile : Measure Space :=
  Measure.sum fun x : Site => ENNReal.ofReal (twoPoint (cutLaw ε g lam R 0) x / cutChi ε g lam R) • Measure.dirac (scaledSite R x)

/-- For `n ≥ 1`, the measure `μ_{n,R}` (e.mun, line 230) on configurations of `2n` points modulo translations, represented with the first point at the origin. The signed
cumulants are nonnegative (Theorem `t.sign`), so `ENNReal.ofReal` clips nothing. For `n = 1` it is `P_R/χ̄_R` as in line 3417. -/
def runningShape (n : ℕ) : Measure (Fin (2 * n) → Space) :=
  Measure.sum fun x : PinnedFamily Site (2 * n) =>
    ENNReal.ofReal (R ^ (n * alphaExp ε - 3 * (n - 1)) / cutChi ε g lam R ^ (2 * n) * signedCumulant (cutLaw ε g lam R 0) x.1) •
      Measure.dirac fun i => scaledSite R (x.1 i)

/-- The coefficient `β_R = 18 α R^{-ε} d_R ∑ₓ K_R(x) (G_R*G_R*G_R)(x)` (e.flow.beta, line 2022). The threefold convolution is written out:
`(G*G*G)(x) = ∑_{y,z} G(y) G(z) G(x-y-z)`. -/
def runningBeta : ℝ :=
  18 * alphaExp ε * R ^ (-ε) * cutMass ε R *
    ∑' x : Site × Site × Site, smoothingKernel R x.1 *
      (twoPoint (cutLaw ε g lam R 0) x.2.1 * twoPoint (cutLaw ε g lam R 0) x.2.2 * twoPoint (cutLaw ε g lam R 0) (x.1 - x.2.1 - x.2.2))

/-- `f^R(x) = R^{-(3+α)/2} f(x/R)`, the function on the lattice that belongs to the function `f` on `ℝ³` (lines 3087, 3333). -/
def unitSource (f : Space → ℝ) : Field := fun x => R ^ (-((3 + alphaExp ε) / 2)) * f (scaledSite R x)

/-- `W_R(f) = log E_R[exp(R^{-(3+α)/2} ∑ₓ f(x/R)φ(x))]` (e.thm.WR, lines 284–287). -/
def runningW (f : Space → ℝ) : ℝ := Real.log (∫ φ, Real.exp (fieldPairing (unitSource ε R f) φ) ∂cutLaw ε g lam R 0)

/-- For a nonempty family `q`, the derivative `d^ℓW_R(h)[q₁,…,q_ℓ] = cum_{R,h^R}(⟨q₁^R,φ⟩,…,⟨q_ℓ^R,φ⟩)` (e.src.dW, line 3111). -/
def runningWDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] (h : Space → ℝ) (q : ι → Space → ℝ) : ℝ :=
  logZDeriv (cutLaw ε g lam R (unitSource ε R h)) fun i => unitSource ε R (q i)

end

/-- The length `R_* exp((C₀/ε)(log(1/ε) + log₊(ε/min(g,1))))` (e.Rg, line 236), for `ε > 0`. -/
def lateLengthWith (C₀ Rstar ε : ℝ) (g : ℝ≥0∞) : ℝ :=
  Rstar * Real.exp (C₀ / ε * (Real.log (1 / ε) + Real.posLog (ε / (min g 1).toReal)))

/-- The length `R_g` beyond which lengths are late (e.Rg, line 236), with `C₀ = 3` (line 3425). -/
def lateLength (Rstar ε : ℝ) (g : ℝ≥0∞) : ℝ := lateLengthWith 3 Rstar ε g

/-! ### Checks -/

/-- `d_R R^α` does not depend on `R`, so `y_R = d₁ χ̄_R` (line 1789). -/
theorem runningMass_eq_mul_scaledChi (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ) :
    runningMass ε g lam R = cutMass ε 1 * scaledChi ε g lam R := by
  simp only [runningMass, scaledChi, cutMass, Real.one_rpow]
  ring

/-- The exponent and the normalisation in `runningShape` for `n = 2`: `R^{2α-3} = R^ε` (lines 230–233). -/
theorem runningShape_two_exponent (ε : ℝ) : ((2 : ℕ) : ℝ) * alphaExp ε - 3 * (((2 : ℕ) : ℝ) - 1) = ε := by
  unfold alphaExp
  push_cast
  ring

/-- `R_g = R_*` times a power of `1/ε` if `ε ≤ min(g,1)`; in particular for the Ising model (line 236). -/
theorem lateLengthWith_top {C₀ Rstar ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    lateLengthWith C₀ Rstar ε ⊤ = Rstar * Real.exp (C₀ / ε * Real.log (1 / ε)) := by
  have h : Real.posLog ε = 0 := by
    rw [Real.posLog, max_eq_left (Real.log_nonpos h0.le h1)]
  simp [lateLengthWith, h]

end Phi44Eps
