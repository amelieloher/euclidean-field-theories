module

public import SigmaModel.Defs.Observations

/-!
# u.model.level-smooth

The observed density and the mixed-derivative formula are literal (L332–L337, L763–L773).
Used by t.stiff/i (L349–L353), u.s67.finite-side (L2664–L2676) and x.s89.history
(L2721–L2726, L2765). Those users supply the bump and preceding strengths.
Use b.param-smooth for the output integrals.
-/

@[expose] public section

open scoped ContDiff

namespace SigmaModel

/-- The output density is positive on spin configurations and has a smooth ambient
extension, of use when taking derivatives in other directions. -/
def LevelDensitySmooth.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (L : ℕ) [NeZero L], 8 ≤ L → ∀ (β : ℝ), 0 < β →
    ∀ (w : ℕ) [NeZero w], 3 ≤ w → ∀ (j : ℕ) (b : ℕ → ℝ),
      (∀ i < j, 0 < b i) →
      ∃ f : (Site w w → Amb n) → ℝ, ContDiff ℝ ∞ f ∧
        ∀ V : Config (Site w w) n,
          0 < f (fun x => (V x : Amb n)) ∧
          f (fun x => (V x : Amb n)) =
            obsIter φ L w j b (fun q => Real.exp (-torusEnergy β q)) V

/-- The formula uses strengths only at levels strictly below the output level.
Use LevelDensitySmooth with the smooth tilts and logarithm. -/
def LevelSmooth.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (L : ℕ) [NeZero L], 8 ≤ L → ∀ (β : ℝ), 0 < β →
    ∀ (w : ℕ) [NeZero w], 3 ≤ w → ∀ (j : ℕ) (b : ℕ → ℝ),
      (∀ i < j, 0 < b i) → StiffnessSumValid n φ L w β j b

end SigmaModel
