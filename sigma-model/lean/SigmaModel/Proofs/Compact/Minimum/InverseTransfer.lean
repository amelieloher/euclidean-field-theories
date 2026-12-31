module

public import SigmaModel.Proofs.Compact.Minimum.GridBounds

/-!
# Apply the weighted matrix inverse estimate to scalar spin labels,
P2:L1049.
-/

public section

open scoped Matrix

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

theorem grid_weighted_inverse (g : Grid) (n : ℕ) (C a γ κ ε M c : ℝ)
    (hInv : ∀ (X : Type) [Fintype X] [DecidableEq X] [PseudoMetricSpace X],
      ∀ (A B : Matrix X X ℝ), A.IsSymm →
      (∀ v : X → ℝ, γ * (∑ x, v x ^ 2) ≤ ∑ x, v x * (A *ᵥ v) x) →
      (∀ x y, |A x y| ≤ C * Real.exp (-a * dist x y)) →
      (∀ x : X, ∑ y : X, Real.exp (-(a / 4) * dist x y) ≤ κ) →
      (∀ x y, |B x y - A x y| ≤ ε * Real.exp (-a * dist x y)) →
      IsUnit B ∧ ∀ x y, |B⁻¹ x y| ≤ M * Real.exp (-c * dist x y))
    (A B : Matrix (g.X × Fin n) (g.X × Fin n) ℝ) (hA : A.IsSymm)
    (hcoerc : ∀ v, γ * ∑ x, v x ^ 2 ≤ quadratic A v)
    (hdec : ∀ i j, |A i j| ≤ C * Real.exp (-a * siteDist (g.index i.1) (g.index j.1)))
    (hmass : ∀ i : g.X × Fin n, ∑ j : g.X × Fin n,
      Real.exp (-(a / 4) * siteDist (g.index i.1) (g.index j.1)) ≤ κ)
    (hpert : ∀ i j, |B i j - A i j| ≤ ε * Real.exp (-a * siteDist (g.index i.1) (g.index j.1))) :
    IsUnit B ∧ ∀ i j, |B⁻¹ i j| ≤ M * Real.exp (-c * siteDist (g.index i.1) (g.index j.1)) := by
  have hc (v : g.X × Fin n → ℝ) :
      γ * ∑ x, v x ^ 2 ≤ ∑ x, v x * (A *ᵥ v) x := by
    simpa only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hcoerc v
  exact @hInv _ _ _ (fineMetric g n) A B hA hc hdec hmass hpert

end

end SigmaModel.CompactMinimumTools
