module

public import SigmaModel.Defs.Scales
public import SigmaModel.Statements.Model.LevelSmooth

/-!
# t.stiff/i, L349 and L2664–2678

The corrected statement expresses the limit via the fixed `IsStrength` relation.
-/

@[expose] public section

namespace SigmaModel

/-- t.stiff/i, L349 and L2664–2678. Let `w` grow with the other data fixed.
`StiffnessSumValid` comes from `LevelSmooth` and positivity of the previous
strengths. Uniqueness between choices of cutoffs is `IsStrength.unique`. -/
def DriftIntrinsicStrength.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ, IsBump φ →
    ∀ (L : ℕ) [NeZero L], 8 ≤ L →
    ∀ (C_L c C H β : ℝ), 3 ≤ C_L → 0 < c → 0 ≤ C → 1 < H → H ≤ β →
      let N := gridTop n L H β
      ∀ (b : ℕ → ℝ), b 0 = β → (∀ j ≤ N, 0 < b j) →
        (∀ j ≤ N, ∀ (w : ℕ) [NeZero w],
          (∀ i ≤ j, C_L * stepM n L H (N - i) ≤ (L : ℝ) ^ (j - i) * w) →
          ∀ (e v : Amb n) (h : IsFrame e v), |stiffnessSum h φ L w β j b - b j| ≤
            C * Real.exp (-(c * w / stepM n L H (N - j)))) →
        IsStrength n φ L β N b

end SigmaModel

