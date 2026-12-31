module

public import SigmaModel.Defs.Screen.Profiles

/-!
# Local tail, disjoint trials and ball bound
l.scr.local/i and e.scr.ball, L5771–L5808 and L6308–L6315.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory
open scoped ENat

namespace SigmaModel

open FormCalc Bg

/-- l.scr.local/i, L5773–L5776 and L5785–L5797. Uses Bg.LocalisationPair.Stmt
and the pair normal equations. If D is empty the source is zero. Integer layers
suffice since the contracted distance is an extended natural. The smooth source and
the potential define L² classes in the finite product. -/
def ScreenLocalTail.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (t w : ℕ), (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β h : ℝ) (X P D : Finset (Site t w)), 0 < β → 1 ≤ h → P ⊆ X → D ⊆ X →
    Disjoint P D → ∀ (η : Config (Site t w) n) (K : (X → Amb n) → ℝ) (s : X → ℝ),
    IsScoreData β (bondCount ((↑) : X → Site t w)) (exteriorField X η) K
      {x | (x : Site t w) ∈ P} (fun _ => 0) s →
    (∀ x, s x ≤ h) →
    let ν := scoreLaw β (bondCount ((↑) : X → Site t w)) (exteriorField X η) K
    let w' := fun x => s x / √β
    ∀ V : Smooth ℝ X n 1,
      (∀ q (x : X) (i : Fin n), (x : Site t w) ∉ D → V.val q (fun _ => (x, i)) = 0) →
      (∀ q q', (∀ x : X, (x : Site t w) ∈ D → q x = q' x) → V.val q = V.val q') →
      ∀ j : ℕ,
        let U := cls ν V.val
        (∑ x : X, if (j : ℕ∞) ≤ screenDistSet P D x then labelCost w' U x else 0) ≤
          C * Real.exp (-c * j / h) * minCost w' U

/-- e.scr.ball, L5802–L5808. Uses ScreenLocalTail.Stmt, linearity of minPair
and Minkowski. Bg.LawInstances.Stmt identifies the weighted law.
This form also serves L6308–L6311 with P empty and the weight 1.
The exterior law is arbitrary and the conditional energy functions are integrated using
Bg.FibreLabelsMeasurable.Stmt and the finite-volume smooth weight. -/
def ScreenBallEnergy.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ (t w : ℕ), (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ) (h : ℕ) (r K : ℝ), 0 < β → 1 ≤ h → (h : ℝ) ≤ r → 0 ≤ K →
    ∀ (X P : Finset (Site t w)) (y : Site t w), P ⊆ screenBall X y r →
    ∀ (Q : Finset (Site t w))
      (s : X → ℝ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A →
    (∀ a ∈ Q, square a h ⊆ X \ P) →
    (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint (square a h) (square b h)) →
    (∀ x, 0 < s x ∧ s x ≤ h) →
    ∀ (J : Config (Site t w) n → ℝ), (∀ q, 0 ≤ J q) → Continuous J →
      (∀ q q', Set.EqOn q q' P → J q = J q') →
      (∀ η : Config (Site t w) n, ∃ f : (X → Amb n) → ℝ,
        ContDiff ℝ ∞ f ∧
        (∀ u v, (∀ x : X, (x : Site t w) ∈ P → u x = v x) → f u = f v) ∧
        (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
          LinearMap.det (g.toLinearEquiv : Amb n →ₗ[ℝ] Amb n) = 1 →
          ∀ u, f (fun x => g (u x)) = f u) ∧
        ∀ q : Config X n, J (glue X q η) = Real.exp (-f (ambient q))) →
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      let V := fun (Q' : Finset (Site t w)) (η : Config (Site t w) n) =>
        screenRotation (screenWeightedLaw β X η J) β s
          (Finset.univ.filter fun x : X => (x : Site t w) ∈ Q'.biUnion fun a => square a h) A
      let v := fun x => s x / √β
      (∀ a ≥ r, ∀ Q' ⊆ Q, Q'.biUnion (fun b => square b h) ⊆ screenBall X y a →
        (h : ℝ) ^ 2 * (∫ η, minCost v (V Q' η) ∂μ) ≤ K * a ^ 2) →
      (h : ℝ) ^ 2 * (∫ η, ∑ x : X, if (x : Site t w) ∈ screenBall X y r
        then labelCost v (V Q η) x else 0 ∂μ) ≤ C * K * r ^ 2

end SigmaModel

