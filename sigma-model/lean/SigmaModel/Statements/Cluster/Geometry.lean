module

public import SigmaModel.Defs.Cluster.Screening
public import SigmaModel.Statements.Bg.Lattice.TorusPaths

/-!
# Scales, distance and slowed tiles
x.s1415.scale, x.s1415.distP, x.s1415.slow, L5705–L5723, L5773 and L5812–L5839.
-/

@[expose] public section

open scoped ENat

namespace SigmaModel

/-- x.s1415.scale, L5705–L5709 and L5715–L5723.
Inputs: gridTop, logLength, rBeta. The corrected statement makes the entry domain explicit.
The moment and pressure bounds determining j₀ belong to l.scr.entry. -/
def ScreenScale.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (L : ℕ), 2 ≤ L → IsDyadic L →
    ∀ (H : ℝ), 1 ≤ H → ∀ (j₀ : ℕ),
      ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ H ≤ β₀ ∧
        ∀ β ≥ β₀, j₀ ≤ gridTop n L H β ∧ 0 < screenBase n L j₀ H β ∧
          c * rBeta n β ≤ screenBase n L j₀ H β ∧
          (screenBase n L j₀ H β : ℝ) ≤ C * rBeta n β ∧
          β ≤ C * screenLog (screenBase n L j₀ H β) 1

/-- x.s1415.distP, L5773 and the cutoffs in L5786–L5797.
Inputs: Bg.TorusPaths.Stmt. The distances work on the plane and legal tori;
an empty source set has infinite distance. -/
def ScreenDistance.Stmt : Prop :=
  ∀ (t w : ℕ), (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (P D : Finset (Site t w)) (x y z : Site t w),
      screenDist P x x = 0 ∧ screenDist P x y = screenDist P y x ∧
      screenDist P x z ≤ screenDist P x y + screenDist P y z ∧
      screenDist P x y ≤ siteDist x y ∧
      (screenDist P x y = 0 ↔ x = y ∨ x ∈ P ∧ y ∈ P) ∧
      (x ∈ D → screenDistSet P D x = 0) ∧
      (D = ∅ → screenDistSet P D x = ⊤) ∧
      screenDistSet P D x ≤ (screenDist P x y : ℕ∞) + screenDistSet P D y

/-- x.s1415.slow, L5812–L5815 and L5835–L5839.
Inputs: ScreenDistance.Stmt and Bg.TorusPaths.Stmt. E may be empty. -/
def ScreenSpeed.Stmt : Prop :=
  ∀ (εloc : ℝ), 0 < εloc → εloc < 1 →
    ∀ (t w : ℕ), (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (h ε : ℝ), 1 ≤ h → 0 < ε → ε < εloc →
    ∀ (X E : Finset (Site t w)), E ⊆ X →
    let s := screenSpeed h ε εloc E
    (∀ x, 0 < s x ∧ s x ≤ h) ∧
    (∀ x ∈ E, s x = ε ∧ x ∈ screenSlowSites X s) ∧
    (∀ x y, |s x - s y| ≤ εloc * siteDist x y) ∧
    (∀ x ∈ screenSlowSites X s, ∀ y, siteDist x y ≤ 1 → s y ≤ 2)

/-- x.s1415.slow, L5827 and L5835, used in L5871–L5886 and L6098–L6109.
Inputs: ScreenSpeed.Stmt, Bg.TorusPaths.Stmt. X is tiled at the top side.
A square of side 10S can be tiled whenever the top side divides S.
Below the top side the parent of a retained tile failed, so the tile is near E: this places
the regions of the lengths ℓ in L5875 and L6102. -/
def ScreenRetained.Stmt : Prop :=
  ∀ (L : ℕ), 2 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ (εloc : ℝ), 0 < εloc → εloc < 1 →
    ∀ (J t w : ℕ), (t = 0 ∨ 3 ≤ t ∧ L ^ J ∣ t) →
    (w = 0 ∨ 3 ≤ w ∧ L ^ J ∣ w) →
    ∀ (X E : Finset (Site t w)) (o : Site t w), E ⊆ X →
    (∀ x ∈ X, screenTile o (L ^ J) x ⊆ X) →
    ∀ (ε : ℝ), 0 < ε → ε < εloc →
    let s := screenSpeed (L ^ J) ε εloc E
    (∀ j ≤ J, ∀ x ∈ screenRetained X o L J j s,
      (L ^ j : ℕ) ≤ s x ∧ ∀ y, siteDist x y ≤ 1 → s y ≤ C * (L ^ j : ℕ)) ∧
    (∀ j < J, ∀ x ∈ screenRetained X o L J j s,
      ∃ y ∈ E, (siteDist x y : ℝ) ≤ C / εloc * (L ^ j : ℕ)) ∧
    (∀ j ≤ J, ∀ x ∈ screenRetained X o L J j s,
      screenTile o (L ^ j) x ⊆ screenRetained X o L J j s) ∧
    (∀ x ∈ X, x ∈ screenSlowSites X s ↔ ¬ ∃ j ≤ J, x ∈ screenRetained X o L J j s) ∧
    ∀ j k, j ≠ k → Disjoint (screenRetained X o L J j s) (screenRetained X o L J k s)

end SigmaModel
