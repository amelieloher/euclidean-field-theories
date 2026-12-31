module

public import SigmaModel.Defs.Screen.Box
public import SigmaModel.Defs.Cost.Cells
public import SigmaModel.Statements.Bg.Laws.CondTower

/-!
# Observables for the box estimates
e.scr.ball, e.scr.hole, l.scr.pair/i, l.scr.pair/ii, e.scr.amplitude,
u.s1415.interior and u.s1415.commbounds, L5802–L5808 and L5856–L6078.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

open FormCalc Bg

noncomputable section

variable {n t w : ℕ}

/-- The maximum-norm ball clipped to X. -/
def screenBall (X : Finset (Site t w)) (y : Site t w) (r : ℝ) : Finset (Site t w) :=
  X.filter fun x => (siteMaxDist y x : ℝ) ≤ r

/-- Tiles of side ℓ read in the forward coordinate chart of a square with corner a.
The forward chart works for wrapping squares and periods indivisible by ℓ.
On positive periods divisible by ℓ > 0 it agrees with the aligned Cluster grid. -/
def screenTiles (X : Finset (Site t w)) (a : Site t w) (ℓ : ℕ) :
    Finset (Finset (Site t w)) :=
  X.image (costCell a ℓ)

/-- The original score in X, including the bonds from X to its exterior. -/
def screenBoxScore (β : ℝ) (X : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ)
    (f : Site t w → ℝ) (η : Config (Site t w) n) : ℝ :=
  rotScore β (bondCount ((↑) : X → Site t w)) (exteriorField X η)
    (fun x : X => f x) A (ambient (X.restrict η))

/-- Allow the single translated profile and the difference of two close translates.
Only the first centre needs the boundary margin. -/
def IsScreenScoreProfile (X : Finset (Site t w)) (r₀ : ℕ) (u v : ℝ)
    (χ : Amb 2 → ℝ) (y : Site t w) (f : Site t w → ℝ) (d : ℝ) : Prop :=
  (∀ x ∉ X, 4 * v + 10 ≤ siteDist y x) ∧
    let F := screenProfile χ u v
    (f = screenProfileAt F y ∧ d = screenProfileSingleBound u v) ∨
    ∃ z : Site t w, screenProfileAt (fun x => ‖x‖) y z ≤ 3 * (r₀ : ℝ) ∧
      f = (fun x => screenProfileAt F y x - screenProfileAt F z x) ∧
      d = screenProfileDiffBound u v (screenProfileAt (fun x => ‖x‖) y z)

/-- Scale hypotheses from L5721–L5723 and L5881, used below the entry length.
The constant K bounds β/b(1) uniformly in β. -/
def IsScreenScaleData (n L J : ℕ) (K β : ℝ) (B : ℕ → ℝ) : Prop :=
  1 ≤ β ∧ β ≤ K * screenLog (L ^ J : ℕ) 1 ∧
    ∀ j ≤ J, 1 ≤ B j ∧ IsRemaining n β ((L : ℝ) ^ j) (B j)

/-- Conditional inverse norm of a field on the full lattice, with the labels restricted to X. -/
def screenBoxInverse (β h : ℝ) (X : Finset (Site t w)) {p : ℕ}
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (η : Config (Site t w) n) : ℝ :=
  screenInverseSq (fun _ => h / √β) (boxCls β X V η)

/-- The weighted label cutoff of L6015, using the one-bond distance to the exterior. -/
def screenInteriorCutoff (X : Finset (Site t w)) (h : ℝ) (x : Site t w) : ℝ :=
  min 1 (max 0 ((↑(sInf {m : ℕ | ∃ y ∉ X, m = siteDist x y}) - 2 * h) / h))

end

end SigmaModel

