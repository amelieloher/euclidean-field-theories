module

public import SigmaModel.Statements.Moves.Selection

/-! u.cpt.mass-fill, u.cpt.ordinary-replace (P2:L1651–1684).
Weighted availability from endpoint candidates. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

noncomputable section

/-- The moves at n=3 exist at every running field with a selecting chord or a large weighted
sum, P2:L1651–1684. The weighted decrease of the filling holds after dividing by the
weight at the centre.
The side margin and fixed penalty profile are required by P2:L1653–1669.
The additional local balance, maximum and variation tests are those of P2:L1740.
The constant of the maximum test bounds the sum of all the weights (`CompactBondWeightSum`),
so that the test bounds the rise of every weighted sum, P2:L1671–1675. -/
def CompactReplacementAvailability.Stmt : Prop :=
  ∃ Cw : ℝ, 0 < Cw ∧
  (∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ rate : ℝ, 0 < rate → rate < 1 → ∀ x : Site R R,
    (∑ e : Bond R, Real.exp (-rate * bondDistance x e)) ≤ Cw * rate⁻¹ ^ 2) ∧
  ∀ cstar Cstar csp : ℝ, 0 < cstar → 0 < Cstar → 0 < csp →
    ∃ ε : ℝ, 0 < ε ∧
    ∀ C c agr : ℝ, 0 < C → 0 < c → 0 < agr →
    ∀ π : PassProfile 1 2, ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ 1 → 0 < τ → τ ≤ τ₀ →
    ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ T : ℝ, 0 < T → T ≤ T₀ →
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1 ∧
    ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
    ∀ (A₀ : ℝ) (D₀ : ℕ), 0 < A₀ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ d : Tests, d.Valid → d.penProfile = π → d.ζ = ζ → d.τ = τ → d.T = T → d.rate = ω → d.δ ≤ δ₀ →
    ∀ s₀ : ℕ, (s₀ : ℝ) ≤ A₀ * (1 + |Real.log d.δ|) ^ D₀ →
    ∃ (k Rmin : ℕ) (dstar : ℝ), 0 < k ∧ 0 < dstar ∧
    ∀ (R : ℕ) [NeZero R], Rmin ≤ R → 100 * (k + 1) ≤ R →
      (2000 : ℝ) * (d.δ ^ (-5/4 : ℝ) + s₀ + 1) ≤ R →
    ∀ (U : Config (Site R R) 3 → ℝ) (K Kbar : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U → IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
      IsQuadratic cstar Cstar csp Kbar → SparseDefect ε csp K Kbar →
      (∀ v x y, Kbar (x + v) (y + v) = Kbar x y) → IncrementMatch true τ C agr s₀ U U →
    ∀ q : Config (Site R R) 3, Ecut ω q ≤ 6 * T → ∀ (x : Site R R) (high : Bool),
      (if high then 3 * T < weightedEnergy ω q x
        else ∃ e : Bond R, (e.1 = x ∨ e.tip = x) ∧ d.δ ≤ chord q e) →
    ∃ (y : Site R R) (r : ℕ) (q' : Config (Site R R) 3), y ∈ ball x k ∧ r ≤ k ∧
      (∀ z ∉ ball y r, q' z = q z) ∧ (∀ e : Bond R, chord q' e ≤ τ / 16) ∧
      (∀ e : Bond R, e.1 ∈ ball y r ∨ e.tip ∈ ball y r →
        chord q e ≤ τ / 16) ∧
      spinEnergy d U q' - spinEnergy d U q ≤ -d.δ ^ 20 ∧
      let P := ball y r
      let power := fun v : Config (Site R R) 3 =>
        ∑ e : Bond R, if e.1 ∈ P ∨ e.tip ∈ P then chord v e ^ p else 0
      let filling := r < 3 * ⌊1 / ω⌋₊ ∧
        Real.exp 6 * power q' - Real.exp (-6) * power q ≤ -2 * dstar
      let ordinary :=
        (∀ e : Bond R, e.1 ∈ P ∨ e.tip ∈ P → Cw * ω⁻¹ ^ 2 * chord q' e ^ p ≤ T / 8) ∨
        localPowerVariation q q' P ≤ T / 8
      if high then filling ∧ ∀ x', Real.exp (ω * siteDist x' y) *
          (weightedEnergy ω q' x' - weightedEnergy ω q x') ≤ -dstar
      else (filling ∨ ordinary) ∧
        ∀ x', weightedEnergy ω q' x' ≤ weightedEnergy ω q x' + T / 8

end
end SigmaModel
