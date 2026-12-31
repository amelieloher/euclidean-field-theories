module

public import SigmaModel.Statements.Screen.Inverse

/-!
# Inverse norms of separated rotations and scores
l.scr.pair/i, l.scr.pair/ii, u.s1415.separate and u.s1415.telescope, L5895–L5969.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc Bg

/-- u.s1415.separate, L5918–L5933. Uses FormCalc.CutoffFamily.Stmt, FormCalc.HodgeRestrict.Stmt,
FormCalc.HodgeNormDual.Stmt and Bg.CondTower.Stmt. The cutoff family
has a summed square bound M and a summed squared change D² on each bond.
Continuous source components have square-integrable restrictions by compactness.
ScreenInverseMeasurable.Stmt gives integrability of the inverse norms. -/
def ScreenSeparatedDual.Stmt : Prop :=
  ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β h r M D : ℝ), 0 < β → 0 < h → h ≤ r → 0 ≤ M → 0 ≤ D →
    ∀ (X : Finset (Site t w)) (p : ℕ), p ≤ 1 →
    ∀ (F : Type) [Fintype F] (Y : F → Finset (Site t w)), (∀ i, Y i ⊆ X) →
    ∀ (χ : F → (Fin (p + 1) → Site t w) → ℝ),
    (∀ i (σ : Equiv.Perm (Fin (p + 1))) l, χ i (l ∘ σ) = χ i l) →
    (∀ i l, (∃ k, l k ∉ Y i) → χ i l = 0) →
    (∀ l, ∑ i, (χ i l) ^ 2 ≤ M) →
    (∀ x y, siteDist x y = 1 → ∀ l : Fin p → Site t w,
      ∑ i, (χ i (Fin.cons x l) - χ i (Fin.cons y l)) ^ 2 ≤ D ^ 2) →
    ∀ (V : F → Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ),
    (∀ i I, Continuous fun q => V i q I) →
    (∀ i (Z : Finset (Site t w)) η (q : Config Z n),
      arr (boxArr Z (V i) η q) ∈ fibre ℂ q (p + 1)) →
    (∀ i q I, V i q I ≠ 0 → χ i (labels I) = 1) →
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      (∫ η, screenBoxInverse β r X (fun q I => ∑ i, V i q I) η ∂μ) ≤
        (2 * M + 4 * (p + 1 : ℕ) * h ^ 2 * D ^ 2) *
          ∑ i, ∫ η, screenBoxInverse β h (Y i) (V i) η ∂μ

/-- u.s1415.telescope, L5966–L5969. Cauchy–Schwarz in the two shared tensor estimates
leaves the weight L^{-k}. This implies the bound with L^{-2k} of L5966. -/
def ScreenLogTelescope.Stmt : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∃ C : ℝ, 0 < C ∧ ∀ (J j : ℕ),
      (∑ k ∈ Finset.range (min J j + 1),
        ((L : ℝ) ^ k)⁻¹ * screenLog (L ^ J : ℕ) ((L : ℝ) ^ (min J j - k)) ^ 2) ≤
        C * screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) ^ 2

/-- l.scr.pair/i, L5903–L5908 and L5917–L5970. Uses ScreenSeparatedDual.Stmt,
FormCalc.TwoRotations.Stmt, ScreenLogTelescope.Stmt, Bg.CondSeparated.Stmt and
FormCalc.CostSub.Stmt.
The coefficient family lists at most one order of each distinct separated pair.
ScreenInverseMeasurable.Stmt supplies integrability of the joint inverse norm. -/
def ScreenPairWedge.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ K : ℝ, 0 < K →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k j : ℕ), J ≤ k → j ≤ k → IsScreenBox t w (L ^ k) →
    ∀ (a : Site t w) (A A' : Fin n × Fin n), A ∈ planes n → A' ∈ planes n →
    let X := square a (L ^ k)
    let r₀ := L ^ J
    let ℓ := L ^ j
    let T := screenTiles X a ℓ
    ∀ (I : Finset (Finset (Site t w) × Finset (Site t w)))
      (d : Finset (Site t w) × Finset (Site t w) → ℝ),
    (∀ P ∈ I, P.1 ∈ T ∧ P.2 ∈ T ∧ (P.2, P.1) ∉ I ∧
      ∀ x ∈ P.1, ∀ y ∈ P.2, 10 * ℓ ≤ siteMaxDist x y) →
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      let M := screenTraceBound L r₀ J β B X μ
      M < ⊤ →
      let V := fun q I' => (↑(∑ P ∈ I, d P * ∑ x ∈ P.1, ∑ y ∈ P.2,
        screenRotationWedge x y (planeGen A.1 A.2) (planeGen A'.1 A'.2) q I') : ℂ)
      (∫ η, screenBoxInverse β r₀ X V η ∂μ) ≤
        C * M.toReal * screenLog r₀ ℓ ^ 2 / β ^ 2 *
          ∑ P ∈ I, d P ^ 2 * P.1.card * P.2.card

/-- l.scr.pair/ii, L5909–L5913 and L5917–L5970. Uses ScreenSeparatedDual.Stmt,
FormCalc.RotationScore.Stmt, ScreenLogTelescope.Stmt, ScreenHole.Stmt and
FormCalc.CostSub.Stmt.
The score is independent of the enlarged tile conditional on the common exterior.
ScreenInverseMeasurable.Stmt applies to the continuous fields. The corrected statement controls close translates. -/
def ScreenPairScore.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ (K : ℝ) (χ : Amb 2 → ℝ), 0 < K → IsScreenCutoff χ →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k j : ℕ), J ≤ k → j ≤ J → IsScreenBox t w (L ^ k) →
    ∀ (a : Site t w) (A A' : Fin n × Fin n), A ∈ planes n → A' ∈ planes n →
    let X := square a (L ^ k)
    let r₀ := L ^ J
    let ℓ := L ^ j
    let u := screenProfileInner r₀ (1 / 100)
    ∀ (v : ℝ), Real.exp 1 * u ≤ v →
    ∀ (T : Finset (Finset (Site t w))) (y : Finset (Site t w) → Site t w)
      (f : Finset (Site t w) → Site t w → ℝ) (d : Finset (Site t w) → ℝ),
    T ⊆ screenTiles X a ℓ →
    (∀ D ∈ T, y D ∈ D ∧ IsScreenScoreProfile X r₀ u v χ (y D) (f D) (d D)) →
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      let M := screenTraceBound L r₀ J β B X μ
      M < ⊤ →
      let V := fun q (I : Idx (Site t w) n 1) =>
        (↑(∑ D ∈ T, if (I 0).1 ∈ D then
          screenBoxScore β X (planeGen A.1 A.2) (f D) q *
            rotField (planeGen A'.1 A'.2) q (I 0).1 (I 0).2 else 0) : ℂ)
      (∫ η, screenBoxInverse β r₀ X V η ∂μ) ≤
        C * M.toReal * screenLog r₀ ℓ ^ 2 / β * ∑ D ∈ T, (D.card : ℝ) * d D

end SigmaModel

