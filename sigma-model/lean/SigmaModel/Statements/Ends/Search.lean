module

public import SigmaModel.Defs.Ends.Selection

/-!
# u.cpt.mass-fill, u.cpt.ordinary-replace (P2:L1651–1653, L1671)
Finite searches, separated from the filling and energy estimates. The seed
mass search also handles an ordinary search that reaches a high-mass square.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

/-- P2:L1610–1616, L1651. Doubling from a prescribed seed until the outer
square has the bounded mass ratio. The radius can depend on the positive seed
threshold, but is independent of the period and on δ. -/
def CompactMassSeedSquare.Stmt : Prop :=
  ∃ N : ℕ, 0 < N ∧
    ∀ (ω T a : ℝ), 0 < ω → ω < 1/2 → 0 < T → 0 < a →
    let l := ⌊1/ω⌋₊
    ∃ k : ℕ, 0 < k ∧
    ∀ (R : ℕ) [NeZero R], 100*(k+4*l+1) ≤ R →
    ∀ (q : Config (Site R R) 3), Ecut ω q ≤ 6*T →
    ∀ x : Site R R, a ≤ squarePower q x l →
    ∃ y ∈ ball x k,
      a ≤ squarePower q y l ∧ squarePower q y (4*l) ≤ 2*N*squarePower q y l

/-- P2:L1653. Among the disjoint integer boundaries one carries a fraction
of the outer chord power. The old and new powers in the move count only
bonds meeting the interior of the filled square. -/
def CompactMassBoundary.Stmt : Prop :=
  ∀ (R : ℕ) [NeZero R], ∀ l : ℕ, 2 ≤ l → 16*l+3 ≤ R →
    ∀ (q : Config (Site R R) 3) (y : Site R R),
    ∃ m : ℕ, 2*l ≤ m ∧ m ≤ 3*l ∧
      boundaryPower q y m p ≤ squarePower q y (4*l) / l ∧
      insideBonds (ball y l) ⊆ touchingBonds (ball y (m-1)) ∧
      touchingBonds (ball y (m-1)) ⊆ insideBonds (ball y m)

/-- P2:L1671. The doubled-chord search terminates at a bond whose whole
50u^(-5/4) square has chords at most 2u. The chargeable travel is bounded
by the geometric series, even across the periodic cut and on small sides. -/
def CompactMaxChordSearch.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ (q : Config (Site R R) 3) (e : Bond R) (x : Site R R),
      e.1 = x ∨ e.tip = x → δ ≤ chord q e →
    ∃ y ∈ ball x ⌈C*δ^(-5/4:ℝ)⌉₊, ∃ f : Bond R,
      (f.1 = y ∨ f.tip = y) ∧
      chord q e ≤ chord q f ∧
      ∀ g ∈ insideBonds (ball y (radius (50*(chord q f)^(-5/4:ℝ)))),
        chord q g ≤ 2*chord q f

end SigmaModel
