module

public import SigmaModel.Defs.Screen.Retained

/-! x.s1415.slow, the embedded-box tiling for e.scr.hole (L5827–L5835, L5871–L5886). -/

@[expose] public section

namespace SigmaModel

/-- x.s1415.slow for an embedded square, L5827 and L5835, used in L5871–L5886.
Uses the forward cells of Cost and ScreenSpeed.Stmt. The top side divides the side of X.
All bounds use the ambient distance. This is finite geometry, with no integration. -/
def ScreenRetainedBox.Stmt : Prop :=
  ∀ (L : ℕ), 2 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ (εloc : ℝ), 0 < εloc → εloc < 1 →
    ∀ (J k t w : ℕ), J ≤ k → IsScreenBox t w (L ^ k) →
    ∀ (a : Site t w) (E : Finset (Site t w)),
    let X := square a (L ^ k)
    E ⊆ X → ∀ (ε : ℝ), 0 < ε → ε < εloc →
    let s := screenSpeed (L ^ J) ε εloc E
    (∀ j ≤ J, ∀ x ∈ screenBoxRetained X a L J j s,
      (L ^ j : ℕ) ≤ s x ∧ ∀ y, siteDist x y ≤ 1 → s y ≤ C * (L ^ j : ℕ)) ∧
    (∀ j < J, ∀ x ∈ screenBoxRetained X a L J j s,
      ∃ y ∈ E, (siteDist x y : ℝ) ≤ C / εloc * (L ^ j : ℕ)) ∧
    (∀ j ≤ J, ∀ x ∈ screenBoxRetained X a L J j s,
      costCell a (L ^ j) x ⊆ screenBoxRetained X a L J j s) ∧
    (∀ x ∈ X, x ∈ screenSlowSites X s ↔ ¬ ∃ j ≤ J, x ∈ screenBoxRetained X a L J j s) ∧
    ∀ j k, j ≠ k → Disjoint (screenBoxRetained X a L J j s) (screenBoxRetained X a L J k s)

end SigmaModel
