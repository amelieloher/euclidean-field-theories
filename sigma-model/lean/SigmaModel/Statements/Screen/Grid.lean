module

public import SigmaModel.Defs.Screen.Profiles
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import SigmaModel.Statements.Bg.Sphere.Basic

/-!
# Motion of the grid marginal
l.scr.grid, L6083–L6120. Grid densities and motions use the Cluster interface.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Bg

/-- l.scr.grid, L6096–L6113. Uses ScreenFix.Stmt, ScreenSlowEnergy.Stmt,
ScreenSmallEnergy.Stmt, ScreenDecrease.Stmt and the common score lemma.
Bg.LawInstances.Stmt identifies the conditional law used for the score.
Bg.CondLawFubini.Stmt and compactness give measurable integrable tests. -/
def ScreenGridProjectedScore.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ K : ℝ, 0 < K →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k : ℕ),
    let r₀ := L ^ J
    let S := screenSpacing L k r₀
    IsScreenBox t w (10 * S) → (t = 0 ∨ S ∣ t) → (w = 0 ∨ S ∣ w) →
    ∀ (a o : Site t w),
    let X := screenBox S a
    let G := screenGrid o S X
    ∀ (f : Site t w → ℝ), (∀ x ∈ screenInnerBoundary X, f x = 0) →
      (∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 → |f x - f y| ≤ (S : ℝ)⁻¹) →
    ∀ A ∈ planes n, ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      let M := screenTraceBound L r₀ J β B X μ
      M < ⊤ →
      let V := fun η =>
        (∫ q, screenBoxScore β X (planeGen A.1 A.2) f (glue (X \ G) q η)
          ∂condLaw β (X \ G) η) ^ 2
      Integrable V μ ∧ (∫ η, V η ∂μ) ≤ C * M.toReal / (1 + Real.log ((S : ℝ) / r₀))

/-- l.scr.grid, L6086–L6093 and L6114–L6120. Uses
ScreenGridProjectedScore.Stmt, ScreenGridMarginal.Stmt and area invariance.
The motion can be smooth as in ScreenHomotopy.Stmt. The general hypothesis
allows continuity on [0,1] with a derivative away from finitely many joins.
The ratio uses the fixed exterior of each evaluated configuration. -/
def ScreenGridRotation.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ (K Kmot ε : ℝ), 0 < K → 0 ≤ Kmot → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k : ℕ),
    let r₀ := L ^ J
    let S := screenSpacing L k r₀
    IsScreenBox t w (10 * S) → (t = 0 ∨ S ∣ t) → (w = 0 ∨ S ∣ w) →
    ∀ (a o : Site t w),
    let X := screenBox S a
    let G := screenGrid o S X
    ∀ (R : ℝ → Site t w → Amb n ≃ₗᵢ[ℝ] Amb n)
      (V : ℝ → Site t w → Amb n →L[ℝ] Amb n),
      (∀ x ∈ G, R 0 x = LinearIsometryEquiv.refl ℝ _) →
      (∀ x ∈ G, ContinuousOn (fun τ =>
        (R τ x).toContinuousLinearEquiv.toContinuousLinearMap) (Set.Icc 0 1)) →
      (∃ breaks : Finset ℝ, ∀ τ ∈ Set.Ioo (0 : ℝ) 1, τ ∉ breaks →
        ∀ x ∈ G, HasDerivAt
          (fun r => (R r x).toContinuousLinearEquiv.toContinuousLinearMap)
          ((V τ x).comp ((R τ x).toContinuousLinearEquiv.toContinuousLinearMap)) τ) →
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, SpinSkew (V τ x)) →
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ screenInnerBoundary X, V τ x = 0) →
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 →
        ‖V τ x - V τ y‖ ≤ Kmot / S) →
      ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
        μ.bind (condUpdate β X) = μ →
        let M := screenTraceBound L r₀ J β B X μ
        M < ⊤ →
        let A := {q : Config (Site t w) n |
          ε < |Real.log (screenGridDensity β X G q (fun x => rotSpin (R 1 x) (q x))) -
            Real.log (screenGridDensity β X G q (G.restrict q))|}
        MeasurableSet A ∧ μ A ≤ ENNReal.ofReal (C * M.toReal / (1 + Real.log ((S : ℝ) / r₀)))

end SigmaModel

