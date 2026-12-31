module

public import SigmaModel.Defs.Step.Prefix
public import SigmaModel.Statements.Drift.Intrinsic

/-!
# u.s67.finite-side, t.stiff/i, L327–353 and L2664–2678

E1/E2 and V3 enter through `StepRules.HasPrefix` and the coefficient bounds.
The corrected statement is reflected in the intrinsic relation `IsStrength`. The corrected statement keeps the
constants uniform in H and beta while allowing cutoff dependence.
-/

@[expose] public section

namespace SigmaModel

/-- u.s67.finite-side, L2664–2677. `K` and `σ` are fixed before the
cutoffs. The square-grid class gives the density identity for every
configuration. `LevelSmooth` makes the derivative literal on every side at
least three. The constant in the error bound is uniform in the level and side. -/
def DriftFiniteSide.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ, IsBump φ →
    ∀ (L : ℕ) [NeZero L], 8 ≤ L → IsDyadic L →
    ∀ (K : StepRules) (σ : ℕ → ℕ → ℝ) (C_L : ℝ), 3 ≤ C_L →
      K.grid = (fun _ => ordinaryGrid φ L) → K.sym = Finset.univ →
      K.geom.IsValid φ L C_L → (∀ i, CoefBound (K.poly i) σ C_L) →
      ∃ c : ℝ, 0 < c ∧ ∀ (P D : ℝ), 0 ≤ P → 0 ≤ D →
        ∃ H₀ C : ℝ, 1 < H₀ ∧ 0 < C ∧
          ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
          let N := gridTop n L H β
          let s : StepScales n := ⟨L, H, P, D, N⟩
          ∀ (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
            (∀ j ≤ N, K.HasPrefix s C_L β b Y j) → (∀ i ≤ N, s.InRange i (b i)) →
            ∀ j ≤ N, ∀ (w : ℕ) [NeZero w],
              (∀ i ≤ j, C_L * s.M i ≤ (L : ℝ) ^ (j - i) * w) →
              ∀ (e v : Amb n) (h : IsFrame e v), |stiffnessSum h φ L w β j b - b j| ≤
                C * Real.exp (-(c * w / stepM n L H (N - j)))


end SigmaModel

