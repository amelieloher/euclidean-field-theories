module

public import Phi44Eps.Defs.P1a.Critical
public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S8.GaussianCutoff
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Comparison with the Gaussian field: Proposition 8.4 and Lemma 8.5

Paper `paper/phi44eps.tex`, lines 2479–2606. All statements are about the critical field, `lam = criticalMass ε g`, at a length `R ≥ R_*`. Each asserts `CriticalObjectsWellDefined ε g`, the
conditions under which the critical mass, `χ_R` and the running quantities are the paper's (Section 5).

**Constants.** `C_k` depends on `k` only, and `δ, g_w, R_*, ε_*` do not depend on `k`. So `C` is a function of `k` which is chosen before the static constants, and `k` is quantified last.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-- The `j`-fold convolution power `f^j` of a function on `ℤ³` ("Products and powers of translation invariant kernels on `ℤ³` are convolutions", line 2288); `f⁰` is the unit `1_{x=0}`. -/
noncomputable def siteConvPow (f : Site → ℝ) : ℕ → Site → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | j + 1 => siteConv (siteConvPow f j) f

/-- The function `v_R = G_R/χ_R - d_R G_R⁰` (line 2518), the difference of the weights of `P_R` and `P_R⁰`. -/
noncomputable def profileDifference (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (x : Site) : ℝ := profileWeight ε g lam R x - cutMass ε R * gaussianCutKernel ε R x

/-- **The comparison for functions on the lattice** (e.crit.test with e.crit.class, lines 2545 and 2554; intermediate statement for Proposition 8.4, from which both of its parts follow). Paper: "Now suppose
that, for all `x` and `z`, `|ψ(x+z) + ψ(x-z) - 2ψ(x)| ≤ (|z|²/R²)(1 + (|x|+|z|)/R)^k`. … we obtain `|∑ₓ ψ(x) v_R(x)| ≤ C_k (g_R + (R/R_*)^{-1/4})`."

Form. The hypothesis implies that `ψ` grows at most polynomially, so the series converges absolutely; this is asserted. -/
def ProfileComparison.partTest.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∃ C : ℕ → ℝ, ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧
    ∀ R : ℝ, K.Rstar ≤ R → ∀ (k : ℕ) (ψ : Site → ℝ),
      (∀ x z : Site, |ψ (x + z) + ψ (x - z) - 2 * ψ x| ≤ siteNorm z ^ 2 / R ^ 2 * (1 + (siteNorm x + siteNorm z) / R) ^ k) →
      Summable (fun x => ψ x * profileDifference ε g (criticalMass ε g) R x) ∧
      |∑' x : Site, ψ x * profileDifference ε g (criticalMass ε g) R x| ≤
        C k * (runningCoupling ε g (criticalMass ε g) R + (R / K.Rstar) ^ (-(1 / 4 : ℝ)))

/-- **Proposition 8.4, Comparison with the Gaussian field** (`p.crit.gauss`, line 2491), the first bound (e.crit.gauss). Paper: "Let `0 ≤ ε < ε_*` and `0 < g ≤ ∞`. For the critical field, `R ≥ R_*`, `k ≥ 0` and every
`f ∈ C²(ℝ³)` with `|∂²f(z)| ≤ (1+|z|)^k`, `|∫ f dP_R - ∫ f dP_R⁰| ≤ C_k (g_R + (R/R_*)^{-1/4})`."

Form. `k` is a natural number; for a real `k ≥ 0` one takes the next integer. `|∂²f|` is the norm of the second derivative as a bilinear form, which is the smallest of the usual norms, so the hypothesis is the
weakest one. `f` is integrable under both measures; this is asserted. -/
def ProfileComparison.partSmooth.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∃ C : ℕ → ℝ, ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧
    ∀ R : ℝ, K.Rstar ≤ R → ∀ (k : ℕ) (f : Space → ℝ), ContDiff ℝ 2 f → (∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ (1 + ‖z‖) ^ k) →
      Integrable f (runningProfile ε g (criticalMass ε g) R) ∧ Integrable f (gaussianProfile ε R) ∧
      |∫ z, f z ∂runningProfile ε g (criticalMass ε g) R - ∫ z, f z ∂gaussianProfile ε R| ≤
        C k * (runningCoupling ε g (criticalMass ε g) R + (R / K.Rstar) ^ (-(1 / 4 : ℝ)))

/-- **Proposition 8.4** (`p.crit.gauss`, line 2491), the pointwise bounds (e.crit.gausspoint). Paper: "For `j = 1,2,3` and every `x ∈ ℤ³`,
`|K_R((d_R G_R)^j - (d_R G_R⁰)^j)(x)| ≤ C_k (g_R + (R/R_*)^{-1/4}) R^{-3} (1+|x|/R)^{-k}`, `K_R (d_R G_R⁰)^j(x) ≤ C_k R^{-3} (1+|x|/R)^{-k}`."

Form. The products are convolutions of nonnegative summable kernels (`χ_R < ∞`, `∑ₓ G_R⁰(x) = 1/d_R`), so all series converge absolutely; the summability of the two kernels is asserted. The second bound does not contain the critical field. -/
def ProfileComparison.partPointwise.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∃ C : ℕ → ℝ, ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧
    ∀ R : ℝ, K.Rstar ≤ R → ∀ (k j : ℕ) (x : Site), 1 ≤ j → j ≤ 3 →
      let G : Site → ℝ := fun y => cutMass ε R * twoPoint (criticalCutLaw ε g R 0) y
      let G₀ : Site → ℝ := fun y => cutMass ε R * gaussianCutKernel ε R y
      Summable G ∧ Summable G₀ ∧
      |siteConv (smoothingKernel R) (fun y => siteConvPow G j y - siteConvPow G₀ j y) x| ≤
        C k * (runningCoupling ε g (criticalMass ε g) R + (R / K.Rstar) ^ (-(1 / 4 : ℝ))) * R ^ (-3 : ℝ) * (1 + siteNorm x / R) ^ (-(k : ℝ)) ∧
      siteConv (smoothingKernel R) (siteConvPow G₀ j) x ≤ C k * R ^ (-3 : ℝ) * (1 + siteNorm x / R) ^ (-(k : ℝ))

/-- **Lemma 8.5, The coefficient of the flow** (`l.crit.beta`, line 2573). Paper: "For the critical field and `R ≥ R_*`, `|β_R - 9/(2π²)| ≤ C(ε + g_R + (R/R_*)^{-1/4})`." -/
def FlowCoefficient.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧
    ∀ R : ℝ, K.Rstar ≤ R →
      |runningBeta ε g (criticalMass ε g) R - 9 / (2 * Real.pi ^ 2)| ≤
        C * (ε + runningCoupling ε g (criticalMass ε g) R + (R / K.Rstar) ^ (-(1 / 4 : ℝ)))

/-- **The late coupling** (e.thm.Alate; intermediate statement for Theorem A, lines 2620–2628). Paper: "For every `R ≥ R_g`, `β_R = 9/(2π²) + O(ε)` and `g_R = (2π²/9) ε + O(ε²)`", and "This proves the second formula for every choice of
`C₀ ≥ 2` in (e.Rg)". It contains the integration of (e.crit.ginveq) from `T₁` on, and separates it from the rest of the proof of Theorem A.

Form. This is `LateRunningCoupling.Stmt` with an absolute `C`, chosen before `R_*`. That is possible: at `T₁` the bracket of line 2627 is at most `C(R_*)/ε`, and for `C₀ = 2` the factor `e^{-ε(T-T₁)}` is at most `e ε²`, so this term is at most
`e C(R_*) ε ≤ 1` if `ε_*` is small depending on `R_*`; all other constants are absolute. Section 10 chooses its constants before `R_*` and needs this form. -/
def LateCoupling.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧
    ∀ R : ℝ, lateLengthWith 2 K.Rstar ε g ≤ R →
      |runningBeta ε g (criticalMass ε g) R - 9 / (2 * Real.pi ^ 2)| ≤ C * ε ∧
      |runningCoupling ε g (criticalMass ε g) R - 2 * Real.pi ^ 2 / 9 * ε| ≤ C * ε ^ 2

/-! ### Checks -/

/-- The first power is the function itself. -/
theorem siteConvPow_one (f : Site → ℝ) : siteConvPow f 1 = f := by
  funext x
  have h : ∀ y : Site, y ≠ 0 → siteConvPow f 0 y * f (x - y) = 0 := by
    intro y hy
    simp [siteConvPow, hy]
  rw [siteConvPow, siteConv, tsum_eq_single 0 h]
  simp [siteConvPow]

end Phi44Eps
