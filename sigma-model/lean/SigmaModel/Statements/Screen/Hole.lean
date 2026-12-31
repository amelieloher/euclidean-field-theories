module

public import SigmaModel.Statements.Screen.Retained
public import SigmaModel.Statements.Bg.Laws.Basic

/-!
# Annular score with a fixed hole
e.scr.hole, L5856–L5891. The corrected statements are explicit in the domains.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc Bg

/-- e.scr.hole, estimate of the label mass per ball in L5869–L5886.
Uses Bg.CostSmooth.Stmt, Bg.LawInstances.Stmt, ScreenRetainedBox.Stmt, ScreenBallEnergy.Stmt,
ScreenSlowEnergy.Stmt, ScreenSmallEnergy.Stmt, FormCalc.CostSubWeighted.Stmt and
FormCalc.SpeedScale.Stmt.
Measurability comes from Bg.FibreLabelsMeasurable.Stmt and the smooth trace weight.
A finite trace bound and the slow-site estimate give integrability. -/
def ScreenHoleLabelEnergy.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ K : ℝ, 0 < K →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k : ℕ), J ≤ k → IsScreenBox t w (L ^ k) →
    ∀ (a y b : Site t w) (j : ℕ), j ≤ J →
    let X := square a (L ^ k)
    let r₀ := L ^ J
    let h := L ^ j
    let E := screenBall X y (8 * (r₀ : ℝ))
    square b h ⊆ E → exteriorNeighbours (square b h) ⊆ (E : Set (Site t w)) →
    (∀ x ∉ X, (10 * r₀ : ℕ) ≤ siteDist y x) →
    ∀ (A : Fin n × Fin n), A ∈ planes n →
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      let T := screenTraceBound L r₀ J β B X μ
      T < ⊤ → ∀ (ε r : ℝ), 0 < ε → ε < 1 / 100 → 20 * (r₀ : ℝ) ≤ r →
      let s := screenSpeed h ε (1 / 100) E
      let W := fun q : Config (Site t w) n => β * traceRatio β ((h : ℝ) / B j) b h q
      let F := fun η =>
        let ν := screenWeightedLaw β X η W
        let V := screenRotation ν β (fun x => s x) Finset.univ (planeGen A.1 A.2)
        screenLabelEnergy β (fun x : X => s x) V
          (Finset.univ.filter fun x : X => x.val ∈ screenBall X y r ∧ s x = h)
      Integrable F μ ∧
        (∫ η, F η ∂μ) ≤ C * T.toReal * screenLog r₀ h ^ 2 * r ^ 2

/-- e.scr.hole, L5862–L5867 and L5886–L5891. Uses ScreenHoleLabelEnergy.Stmt,
ScreenFix.Stmt, ScreenProfile.Stmt, ScreenProfileSupport.Stmt and the common score estimate.
Weights and conditional inverse norms use Bg.CostSmooth.Stmt and Bg.FibreMeasurable.Stmt.
Bg.LawInstances.Stmt identifies the weighted law. The integral also averages the spins in E. -/
def ScreenHole.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ (K : ℝ) (χ : Amb 2 → ℝ), 0 < K → IsScreenCutoff χ →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k : ℕ), J ≤ k → IsScreenBox t w (L ^ k) →
    ∀ (a y b : Site t w) (j : ℕ), j ≤ J →
    let X := square a (L ^ k)
    let r₀ := L ^ J
    let h := L ^ j
    let E := screenBall X y (8 * (r₀ : ℝ))
    let u := screenProfileInner r₀ (1 / 100)
    square b h ⊆ E → exteriorNeighbours (square b h) ⊆ (E : Set (Site t w)) →
    ∀ (v : ℝ) (f : Site t w → ℝ) (d : ℝ), Real.exp 1 * u ≤ v →
    IsScreenScoreProfile X r₀ u v χ y f d → ∀ A ∈ planes n,
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      let T := screenTraceBound L r₀ J β B X μ
      T < ⊤ →
      let F := fun η =>
        (β * traceRatio β ((h : ℝ) / B j) b h η) *
          screenScalarInverse β (X \ E) η (fun _ => 1)
            (screenBoxScore β X (planeGen A.1 A.2) f) (fun _ => h)
      Integrable F μ ∧ (∫ η, F η ∂μ) ≤ C * T.toReal * screenLog r₀ h ^ 2 * d

end SigmaModel

