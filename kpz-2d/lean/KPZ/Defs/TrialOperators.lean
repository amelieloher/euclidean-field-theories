module

public import KPZ.Defs.Observations
public import Mathlib.Algebra.Polynomial.Monomial

/-! The profile integrals and coefficient maps used in the two trial expansions. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Finite signed measures of n positions (Lemma 6.6). -/
abbrev PositionMeasures (n : ℕ) := SignedMeasure (Fin n → Plane)

/-- Invariance under all permutations of the coordinates (Section 6.3). -/
def IsSymmetricPositions {n : ℕ} (ν : PositionMeasures n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ν.map (fun X => X ∘ σ) = ν

/-- The probability law A_i of positions sampled from the stationary maximiser, with
identification on bounded periodic tests (Section 6.3). -/
def IsStationarySampleLaw (μ : Measure Height) (l : ℝ≥0∞) {n : ℕ} (s : ℝ)
    (ν : PositionMeasures n) : Prop :=
  IsProjectedMeasure l ν ∧
  ∀ f : (Fin n → Plane) → ℝ, Measurable f → IsPeriodicTest l f → (∀ X, |f X| ≤ 1) →
    integrateSigned ν f = ∫ h, ∫ X, f X ∂Measure.pi (fun _ => maximiser s h 0)
      ∂μ

/-- The profile ζ_q after removing the strength from w_{D_q} (Step 2 of the proof of Lemma 6.6). -/
def trialProfile (η : Mollifier) (d D : ℝ) : Plane → ℝ :=
  if 2 * d ≤ D then rescale D (circleProfile η) else rescale d η.autocorr

/-- The scalar γ_q in the decomposition of w_{D_q} (Step 2 of the proof of Lemma 6.6). -/
def trialStrength (η : Mollifier) (d v D : ℝ) : ℝ :=
  if 2 * d ≤ D then referenceCoupling η (d / D) v else v

/-- The term g_q of Step 2 of the proof of Lemma 6.6: the trial-test recursion from
Definition 5.14, using the strength-free multiplier ζ_q in each insertion. The degree c
is the formal height degree. -/
def profileTrialTest (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (s : ℝ) (D : ℕ → ℝ) {n : ℕ}
    (f : (Fin n → Plane) → ℝ) : (q : ℕ) → ℝ → ℕ → (Fin (n + 2 * q) → Plane) → ℝ
  | 0 => fun t c => if c = 0 then freeTransfer l s (s + t) f else 0
  | q + 1 => fun t c Z => ∫ r in (0 : ℝ)..t, freeTransfer l (n := n + 2*q + 2) (s+r) (s+t)
      (insertion (periodize l (trialProfile η d (D q)))
        (profileTrialTest η d l s D f q r) c) Z

/-- The coefficient of u^a in the annular scalar product, in units of scale
(Steps 3 and 4 of the proof of Lemma 6.6). The factors are the truncated series of
u/(1 - u log(Dscale)/(2π)). -/
def annularTrialCoefficient (scale : ℝ) (D : ℕ → ℝ) (q a : ℕ) : ℝ :=
  (∏ h ∈ Finset.range q, ∑ j ∈ Finset.Icc 1 a,
    Polynomial.monomial j ((Real.log (D h * scale) / (2 * Real.pi)) ^ (j-1))).coeff a

end KPZ
