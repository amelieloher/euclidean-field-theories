module

public import Phi44Eps.Statements.S10.Calculus
public import Phi44Eps.Defs.S10.Weights
public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S9.LinearEquation

/-!
# Late laws, the distance of two laws, and Proposition 10.5

Paper `paper/phi44eps.tex`, lines 3425–3485.

**Constants.** `C_w`, `δ`, `g_w`, `R_*`, `ε_*` in the order of `S7/Constants.lean`. The constants of this section come from Sections 8 and 9 and may depend on `δ`, `g_w` and `R_*`, so they stand after `fun K =>`; `θ` is "an absolute constant" (line
3430) and stands before.

**Lengths.** `R₁` and `S` are in `[0,∞]`. "Weak on `[R_*,R₁)`" is `WeakOn` on the set of the real `R` with `R_* ≤ R < R₁`.

**The orthogonal transformation.** For an orthogonal map `O` of `ℝ³` the transformed law of a random field `φ` on `ℝ³` is that of `φ ∘ O⁻¹`. In units of the length its functional is `h ↦ W(h ∘ O)`, its derivatives are `d^ℓW(h ∘ O)[q₁ ∘ O,…]`, and
the measures `P`, `μ_n`, `E_4`, `E_6` are replaced by their images under `O`. The numbers `y`, `g`, `β` do not change. The identity `O = LinearIsometryEquiv.refl ℝ Space` gives the law itself.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Filter
open scoped ENNReal

namespace Phi44Eps

/-- The real lengths `R` with `r ≤ R < R₁`, for `R₁ ≤ ∞`: the interval `[r,R₁)`. -/
def lengthsFrom (r : ℝ) (R₁ : ℝ≥0∞) : Set ℝ := {R | r ≤ R ∧ ENNReal.ofReal R < R₁}

/-! ### Lemma 10.4 -/

/-- **Lemma 10.4, One late law** (`l.fix.late`, line 3432). Paper: "Let a law with the coupling `g` be weak on `[R_*,R₁)`, and let `ε⁻²R_g' ≤ R < R₁`. Then `cε ≤ g_R ≤ Cε` and `‖P_R‖₁ ≤ C`, `‖μ_{n,R}‖₁ ≤ Cε^{n-1}` (`2 ≤ n ≤ 4`),
`‖E_{4,R}‖ ≤ Cε²`, `‖d^ℓW_R‖ ≤ C` (`ℓ ≤ 2`), `‖d^ℓW_R‖ ≤ Cε^{⌈ℓ/2⌉-1}` (`3 ≤ ℓ ≤ 8`). If the law is critical, then `|g_R - 2π²ε/9| ≤ Cε²` and `|β_R g_R - ε| ≤ Cε²`" (e.fix.band).

Form. The law is `E_R` with the coupling `g` and an arbitrary mass `lam` (`b = -lam > 0` in the Ising model). The orders of the derivatives are `ℓ ≥ 1`, as in e.src.norm; `⌈ℓ/2⌉ = (ℓ+1)/2` in `ℕ`. `‖d^ℓW_R‖` is `jetNorm` of Section 9.
The measures `P_R` and `μ_{n,R}` are positive, so `‖·‖₁` is the integral of the weight. -/
def LateLaw.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R₁ : ℝ≥0∞, WeakOn K ε g lam (lengthsFrom K.Rstar R₁) →
      ∀ R : ℝ, ε ^ (-2 : ℝ) * earlyLateLength K.Rstar ε g ≤ R → ENNReal.ofReal R < R₁ →
        (c * ε ≤ runningCoupling ε g lam R ∧ runningCoupling ε g lam R ≤ C * ε) ∧
        displacementNormOne (runningProfile ε g lam R) ≤ ENNReal.ofReal C ∧
        (∀ n ∈ Set.Icc 2 4, configNormOne (runningShape ε g lam R n) ≤ ENNReal.ofReal (C * ε ^ (n - 1))) ∧
        configNorm (latticeMeasure R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ)) ≤ ENNReal.ofReal (C * ε ^ 2) ∧
        (∀ l ∈ Set.Icc 1 2, jetNorm ε R (logZJet ε g lam R) l ≤ ENNReal.ofReal C) ∧
        (∀ l ∈ Set.Icc 3 8, jetNorm ε R (logZJet ε g lam R) l ≤ ENNReal.ofReal (C * ε ^ ((l + 1) / 2 - 1))) ∧
        (lam = criticalMass ε g →
          |runningCoupling ε g lam R - 2 * Real.pi ^ 2 / 9 * ε| ≤ C * ε ^ 2 ∧
          |runningBeta ε g lam R * runningCoupling ε g lam R - ε| ≤ C * ε ^ 2)

/-! ### The distance of two laws -/

/-- The image of a configuration under an orthogonal map of `ℝ³`. -/
def rotateConfig {m : ℕ} (O : Space ≃ₗᵢ[ℝ] Space) (z : Fin m → Space) : Fin m → Space := fun i => O (z i)

/-- The form `T(h ∘ O)[q₁ ∘ O,…,q_ℓ ∘ O]` of the law that is transformed by the orthogonal map `O`. -/
def rotateForm {l : ℕ} (O : Space ≃ₗᵢ[ℝ] Space) (T : SourceForm l) : SourceForm l := fun h q => T (h ∘ O) fun i => q i ∘ O

/-- The distance `dist_R` of two laws (e.fix.distance, line 3452): `|y - ỹ| + ‖P - P̃‖ + ∑_{ℓ ≤ 4} ‖T_ℓ‖ + ε⁻¹(‖E₄ - Ẽ₄‖ + ‖T₅‖ + ‖T₆‖) + ε⁻²(‖E₆ - Ẽ₆‖ + ‖T₇‖ + ‖T₈‖)` with `T_ℓ = d^ℓW - d^ℓW̃`.
The first law has the coupling `g`, the mass `lam` and is seen at the length `R`; the second one has `g'`, `lam'`, is seen at the length `R'` and is transformed by the orthogonal map `O`. The orders are `ℓ ≥ 1`. The distance is in `[0,∞]`. -/
def lawDistance (ε : ℝ) (O : Space ≃ₗᵢ[ℝ] Space) (g : ℝ≥0∞) (lam R : ℝ) (g' : ℝ≥0∞) (lam' R' : ℝ) : ℝ≥0∞ :=
  let T (l : ℕ) : ℝ≥0∞ := formNorm (jetForm ε R (logZJet ε g lam R) l - rotateForm O (jetForm ε R' (logZJet ε g' lam' R') l))
  let E₄ : SignedMeasure (Fin 4 → Space) := latticeMeasure R (quarticRemainder ε g lam R) - (latticeMeasure R' (quarticRemainder ε g' lam' R')).map (rotateConfig O)
  let E₆ : SignedMeasure (Fin 6 → Space) := latticeMeasure R (sexticRemainder ε g lam R) - (latticeMeasure R' (sexticRemainder ε g' lam' R')).map (rotateConfig O)
  ENNReal.ofReal |runningMass ε g lam R - runningMass ε g' lam' R'| +
    displacementNorm (signedDiff (runningProfile ε g lam R) ((runningProfile ε g' lam' R').map O)) + ∑ l ∈ Finset.Icc 1 4, T l +
    ENNReal.ofReal ε⁻¹ * (configNorm E₄ + T 5 + T 6) + ENNReal.ofReal (ε ^ 2)⁻¹ * (configNorm E₆ + T 7 + T 8)

/-- **The distance is bounded** (line 3458; a sentence without a number, used in the proofs of 10.2 and 10.5). Paper: "By Lemma 10.4 it is at most `C`." The hypotheses are those of the two laws of Proposition 10.5. (For `E₆` the paper's bound is
`‖E_{6,R}‖ ≤ Cε²`, from `‖μ_{3,R}‖₁ ≤ Cε²` and the definition of `E_6`.) -/
def LateLawDistance.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ C : ℝ, ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ∀ (g₁ g₂ : ℝ≥0∞) (lam₁ : ℝ), IsFerroParam g₁ (-lam₁) → 0 < g₂ → ∀ R₁ : ℝ≥0∞, WeakOn K ε g₁ lam₁ (lengthsFrom K.Rstar R₁) →
      ∀ R R' : ℝ, ε ^ (-2 : ℝ) * earlyLateLength K.Rstar ε g₁ ≤ R → ENNReal.ofReal R < R₁ → ε ^ (-2 : ℝ) * earlyLateLength K.Rstar ε g₂ ≤ R' →
        ∀ O : Space ≃ₗᵢ[ℝ] Space, lawDistance ε O g₁ lam₁ R g₂ (criticalMass ε g₂) R' ≤ ENNReal.ofReal C

/-! ### Proposition 10.5 -/

/-- **Proposition 10.5, Comparison** (`p.fix.compare`, line 3472). Paper: "Let the first law be weak on `[R_*,N₁S)`, let the second one be critical, and let `N_i ≥ ε⁻²R'_{g_i}`. For every weight, with constants that do not depend on it,
`‖dist‖_w ≤ C(𝓘 + ‖g - g̃‖_w)`" (e.fix.compare), "and `R ∂_R(g - g̃) = (ε - β̃(g + g̃))(g - g̃) + f` with `‖f‖_w ≤ Cε²(𝓘 + ‖g - g̃‖_w)`" (e.fix.scalar). "The same holds if the second law is transformed by an orthogonal map of `ℝ³`."

Form.
* The first law is seen at the length `N₁R`, the second one at `N₂R`, for `1 ≤ R < S`, where `1 < S ≤ ∞`. The set-up of line 3448 is included: `0 < g_i ≤ ∞`, the first mass is arbitrary.
* `O` is an orthogonal map; the identity gives the statement without the transformation. The constants do not depend on `O`.
* `θ` is the absolute constant of (e.fix.wait), `0 < θ ≤ 1/100` (line 3671). It is chosen before `δ`, `g_w`, `R_*` and `ε_*`.
* The norms `‖·‖_w` are suprema in `[0,∞]` (`weightedSup`).
* `f` is determined by the equation (e.fix.scalar), which contains the differentiability of `g - g̃`. -/
def LawComparison.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 100 ∧ ForStaticConstants Cw fun K => ∃ C : ℝ, ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar →
    ∀ (g₁ g₂ : ℝ≥0∞) (lam₁ N₁ N₂ : ℝ) (S : ℝ≥0∞), IsFerroParam g₁ (-lam₁) → 0 < g₂ → 1 < S →
      ε ^ (-2 : ℝ) * earlyLateLength K.Rstar ε g₁ ≤ N₁ → ε ^ (-2 : ℝ) * earlyLateLength K.Rstar ε g₂ ≤ N₂ →
      WeakOn K ε g₁ lam₁ (lengthsFrom K.Rstar (ENNReal.ofReal N₁ * S)) →
      ∀ (O : Space ≃ₗᵢ[ℝ] Space) (w : ℝ → ℝ), IsComparisonWeight θ S w →
        let g : ℝ → ℝ := fun R => runningCoupling ε g₁ lam₁ (N₁ * R)
        let g' : ℝ → ℝ := fun R => runningCoupling ε g₂ (criticalMass ε g₂) (N₂ * R)
        let β' : ℝ → ℝ := fun R => runningBeta ε g₂ (criticalMass ε g₂) (N₂ * R)
        let dist : ℝ → ℝ≥0∞ := fun R => lawDistance ε O g₁ lam₁ (N₁ * R) g₂ (criticalMass ε g₂) (N₂ * R)
        let bound : ℝ≥0∞ := comparisonInitial ε S w (dist 1) + weightedSup S w fun R => ENNReal.ofReal |g R - g' R|
        weightedSup S w dist ≤ ENNReal.ofReal C * bound ∧
        ∃ f : ℝ → ℝ,
          (∀ R ∈ lengthWindow S, HasDerivAt (fun r => g r - g' r) (R⁻¹ * ((ε - β' R * (g R + g' R)) * (g R - g' R) + f R)) R) ∧
          weightedSup S w (fun R => ENNReal.ofReal |f R|) ≤ ENNReal.ofReal (C * ε ^ 2) * bound

/-! ### Checks -/

theorem measurable_rotateConfig {m : ℕ} (O : Space ≃ₗᵢ[ℝ] Space) : Measurable (rotateConfig (m := m) O) :=
  Measurable.of_eval fun i => O.continuous.measurable.comp (measurable_pi_apply i)

theorem rotateForm_refl {l : ℕ} (T : SourceForm l) : rotateForm (LinearIsometryEquiv.refl ℝ Space) T = T := rfl

/-- The differences `T_ℓ` in the distance are the forms of situation (a) of Theorem 9.10, with the second law composed with `O`, and "weak on `[R_*,N₁S)`" is the hypothesis there. -/
theorem jetForm_sub_rotateForm (ε : ℝ) (O : Space ≃ₗᵢ[ℝ] Space) (N g lam) (l : ℕ) (R : ℝ) :
    jetForm ε (N 0 * R) (logZJet ε (g 0) (lam 0) (N 0 * R)) l - rotateForm O (jetForm ε (N 1 * R) (logZJet ε (g 1) (lam 1) (N 1 * R)) l) =
      twoLawForm ε N g lam ![LinearIsometryEquiv.refl ℝ Space, O] l R := rfl

/-- The whole ray `[r,∞)`. -/
theorem lengthsFrom_top (r : ℝ) : lengthsFrom r ⊤ = Set.Ici r := by
  ext R
  simp [lengthsFrom]

end Phi44Eps
