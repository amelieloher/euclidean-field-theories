module

public import KPZ.Defs.Observations
public import KPZ.Statements.Sec05.Interval

/-!
# The trial measures on the torus (Definition 5.14)

Used in Step 1 of the proof of Lemma 6.6 and in Lemma 6.7.

`KPZ/Statements/Sec05/Interval.lean` has the integrals `trialIntegral` of the trial measures against
periodic tests, which is all that Section 5 uses. Section 6 averages the trial measures and
multiplies them, as signed measures on `𝕋_l^n`. On the plane the integrals against periodic tests
do not determine a measure; on the half-open representatives (`IsProjectedMeasure`) they do.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- `ν` is the coefficient of `𝗓^c` of the trial measure `𝒯_i(h)`, as a signed measure on `𝕋_l^n`
(carried by the half-open representatives): its integrals are `trialIntegral`.

Definition 5.14: "The trial measures `𝒯_i = 𝒯_i(H_0)`, `0 ≤ i ≤ J`, are the measures on
`𝕋_l^n` with values in `ℝ[𝗓]/(𝗓^{k+1})` such that
`∫f d𝒯_i = ∑_{j=0}^i ∫f_j(T) dm_{s+T}(H_0)^{⊗(n+2j)}`." -/
def IsTrialCoefficient (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (s : ℝ)
    (D : ℕ → ℝ) (T : ℝ) (i c : ℕ) (h : Height) {n : ℕ}
    (ν : SignedMeasure (Fin n → Plane)) : Prop :=
  IsProjectedMeasure l ν ∧
    ∀ f ∈ unitTests l n, integrateSigned ν f = trialIntegral η d v l s D T i c h f

/-- **There is exactly one trial measure** (the content of "are the measures ... such that",
Definition 5.14). Existence: push the finite measures of `TrialMeasure` through
`projectPositions l`, which preserves every periodic test, and take the difference. Uniqueness:
apply the equality of the integrals to the indicator of the preimage of a Borel set under
`projectPositions l`. By uniqueness the coefficient at `h` is
`(νp h).map (projectPositions l) - (νm h).map (projectPositions l)` for the kernels `νp, νm` of
`TrialMeasure`, hence measurable in `h`; this gives a meaning to `E[𝒯_J]` (Step 1 of the proof of
Lemma 6.6). -/
def TrialCoefficientExistsUnique.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → 1 ≤ l → l < ⊤ →
  ∀ (s T : ℝ) (D : ℕ → ℝ), 0 < s → 0 ≤ T → (∀ j, 0 < D j) →
  ∀ (n i c : ℕ) (h : Height), IsPeriodic l h →
    ∃! ν : SignedMeasure (Fin n → Plane), IsTrialCoefficient η d v l s D T i c h ν

end KPZ
