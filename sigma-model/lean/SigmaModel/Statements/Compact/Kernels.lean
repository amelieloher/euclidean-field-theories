module

public import SigmaModel.Defs.Compact.Energy

/-!
# u.cpt.grid-partition, u.cpt.covariance, u.cpt.taylor

P2:L887–889, L947–965, L1021–1033, L1049.
The actual-grid prediction bound is incoming (P2:L959); its uniform proof and
the sparse strip estimate are obligations of l.clk.pred (P2:L2363–2379).
-/

@[expose] public section

open SigmaModel.Compact
open scoped Matrix

namespace SigmaModel

def CompactGridPartition.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ →
    ∃ B : ℝ, 0 < B ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧
    ∀ g : Grid, g.Legal → L₀ ≤ g.L →
      (∀ x : g.X, ∀ j : Fin 2,
        let a := if j = 0 then x.1.val else x.2.val
        let Y := if j = 0 then (g.index x).1.val else (g.index x).2.val
        axisStart g.L g.remainder Y ≤ a ∧
          a < axisStart g.L g.remainder (Y + 1)) ∧
      (∀ Y, 0 < ∑ x, g.raw φ Y x) ∧
      (∀ Y, ∑ x, g.Q φ Y x = 1) ∧
      (∀ Y x, 0 ≤ g.Q φ Y x ∧ g.Q φ Y x ≤ B / (g.L : ℝ) ^ 2) ∧
      (∀ x μ, siteDist (g.index x) (g.index (x + step g.fine g.fine μ)) ≤ 1)

def CompactCovariance.Stmt : Prop :=
  ∀ (φ : ℝ → ℝ), IsBump φ → ∀ (c C rate : ℝ),
    0 < c → 0 < C → 0 < rate → ∀ L : ℕ, 10 ≤ L →
    ∃ a B η : ℝ, 0 < a ∧ 0 < B ∧ 0 < η ∧
      ∀ (g : Grid) (K : Matrix g.X g.X ℝ), g.Legal → g.L = L →
        IsQuadratic c C rate K →
        (∀ f, a * ∑ x, f x ^ 2 ≤ quadratic (g.A φ K) f) ∧
        g.C φ K * g.A φ K = 1 ∧ g.A φ K * g.C φ K = 1 ∧
        (∀ x y, |g.C φ K x y| ≤ B * Real.exp (-η * siteDist x y)) ∧
        g.A φ K * g.P φ K = (g.Q φ).transpose ∧
        ∀ x, ∑ Y, g.P φ K x Y = 1

/-- P2:L1029–1033. Uniform prediction transfer, assuming the cut-grid estimate,
not the homogeneous prediction theorem of Paper 1. -/
def CompactPredictionTransfer.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ c C : ℝ, 0 < c → 0 < C →
    ∃ D τ₀ : ℝ, 0 < D ∧ 0 < τ₀ ∧
    ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ),
      g.Legal → (∀ x, ∑ Y, g.P φ K x Y = 1) →
      g.PredictionBound φ K c C →
      ∀ u : ℝ, 0 < u → u ≤ τ₀ → ∀ V : Config g.Y n,
        (∀ e, chord V e ≤ u) →
        ∀ x μ, ‖g.predict φ K V x - (V (g.index x) : Amb n)‖ ≤ D * u ∧
          3 / 4 < ‖g.predict φ K V x‖ ∧
          g.L * ‖g.T φ K V (x + step g.fine g.fine μ) - g.T φ K V x‖ ≤ D * u

/-- The Taylor bound and its localized first derivative version. The zero-chord
case of the latter is interpreted on the full torus. -/
def CompactQuarticJets.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ C c Cstar csp : ℝ,
    0 < C → 0 < c → 0 < Cstar → 0 < csp →
    ∃ D η τ₀ : ℝ, 0 < D ∧ 0 < η ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ (τ : ℝ), 0 < τ → τ ≤ τ₀ →
    ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U → IsScalarHessian U K →
      (∀ x y, |K x y| ≤ Cstar * Real.exp (-2 * csp * siteDist x y)) →
      (∀ q ∈ chart τ, ∀ u : ℝ, 0 ≤ u → u ≤ τ →
        (∀ e, chord q e ≤ u) →
        ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ (I : Fin m → Site R R) (v : Fin m → Amb n),
          (∀ j, ‖v j‖ ≤ 1) →
          |jet (remainder K U) q I v| ≤ D * u ^ (4 - m) *
            Real.exp (-η * diameter I)) ∧
      (∀ q ∈ chart τ, ∀ u : ℝ, 0 < u → u ≤ τ →
        ∀ x v, ‖v‖ ≤ 1 →
          (∀ e, (bondDistance x e : ℝ) ≤ u ^ (-1 / 2 : ℝ) →
            chord q e ≤ u) → |jet (remainder K U) q ![x] ![v]| ≤ D * u ^ 3)

/-- The lifted signed translations (P2:L973–978). On unchanged axes the
actual interval and offset are retained, even for a neighbourhood crossing a cut. -/
def CompactGridLiftMatch.Stmt : Prop :=
  ∀ g g' : Grid, g.Legal → g'.Legal →
    ∀ (x : g.X) (x' : g'.X) (s : ℕ)
      (m : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s),
      g.MatchedSites g' x x' s m →
      ∀ j : Fin 2,
        let a : ℤ := if j = 0 then x.1.val else x.2.val
        let a' : ℤ := if j = 0 then x'.1.val else x'.2.val
        (m.sameGrid = true → g.fine = g'.fine →
          (m.sign j = 1 → a' = a + g.L * m.shift j) ∧
          (m.sign j = -1 → a' = g.L * (m.shift j + 1) + 2 * g.remainder - 1 - a)) ∧
        (m.sameGrid = false → g'.remainder = 0 →
          (a' : ZMod g'.fine) = ((a + g.L * m.shift j - g.remainder : ℤ) : ZMod g'.fine))

/-- The plane partition repeats the same irregular blocks, with finite block
support and exactly the same probability weights. Needed by P2:L2360–2379. -/
def CompactLiftGrid.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ → ∀ g : Grid, g.Legal → 10 ≤ g.L →
    (∀ x a : Lattice, g.liftIndex (x + g.fine • a) = g.liftIndex x + g.coarse • a) ∧
    (∀ Y : Lattice, (Function.support (g.liftQ φ Y)).Finite ∧
      HasSum (g.liftQ φ Y) 1) ∧
    ∀ x Y, 0 ≤ g.liftQ φ Y x

end SigmaModel
