module

public import SigmaModel.Defs.Spins
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# b.gap-path-density (geometric part)
P2:L4596–4602, L6209–6211. Measurable interpolation on the finite rectangle.
-/

@[expose] public section

open scoped NNReal

namespace SigmaModel

/-- The vertices of a rectangle with sides a,b in lattice units. -/
abbrev ProbRect (a b : ℕ) := Fin (a+1) × Fin (b+1)

/-- Perimeter vertices, with both endpoints included on each edge. -/
def probRectBoundary {a b : ℕ} (x : ProbRect a b) : Prop :=
  x.1.val = 0 ∨ x.1.val = a ∨ x.2.val = 0 ∨ x.2.val = b

/-- Positive horizontal or vertical edges. -/
def probRectEdge {a b : ℕ} (x y : ProbRect a b) : Prop :=
  (x.1.val + 1 = y.1.val ∧ x.2 = y.2) ∨
  (x.2.val + 1 = y.2.val ∧ x.1 = y.1)

/-- Measurable path selection by filling the three-dimensional box with prescribed
side boundary and bottom/top using the pole construction. The speeds and chords
are bounded uniformly in the endpoint fields. P2:L6209. The input pair may be
arbitrary; all assertions about the path concern pairs with short edges and
equal perimeter spins. -/
def ProbRectSpinPath.Stmt : Prop :=
  ∀ (n : ℕ), 3 < n → ∀ D : ℝ, 0 ≤ D →
    ∃ (C : ℝ≥0) (K₀ : ℕ), 0 < C ∧ 1 ≤ K₀ ∧
      ∀ (K a b : ℕ), K₀ ≤ K → K ≤ a → a ≤ 4*K → K ≤ b → b ≤ 4*K →
        ∃ F : (Config (ProbRect a b) n × Config (ProbRect a b) n) × ℝ →
            Config (ProbRect a b) n,
          Measurable F ∧
          ∀ q q' : Config (ProbRect a b) n,
            (∀ x y, probRectEdge x y → dist (q x) (q y) ≤ D/K ∧
              dist (q' x) (q' y) ≤ D/K) →
            (∀ x, probRectBoundary x → q x = q' x) →
            F ((q,q'),0) = q ∧ F ((q,q'),1) = q' ∧
            (∀ x, LipschitzOnWith C (fun t => F ((q,q'),t) x) (Set.Icc 0 1)) ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              (∀ x, probRectBoundary x → F ((q,q'),t) x = q x) ∧
              ∀ x y, probRectEdge x y →
                dist (F ((q,q'),t) x) (F ((q,q'),t) y) ≤ (C : ℝ)/K

end SigmaModel
