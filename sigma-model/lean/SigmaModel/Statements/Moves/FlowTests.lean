module

public import SigmaModel.Statements.Moves.Selection

/-! u.cpt.ordinary-flow, u.cpt.mass-flow (P2:L1586–1649, L1736–1738). Strict and weak flow tests. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel

noncomputable section

/-- Two levels of tests for the flows at n≥4, P2:L1590–1598, L1618–1648, L1737–1739. The strict
tests have positive mass at running fields; the weak tests alone give all the certificates. Smooth
weights between the two levels need both parts, a set of good directions does not suffice.
The energy of the high flow is S(U+V), P2:L1634. -/
def CompactRegularFlowTests.Stmt : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ C c cstar Cstar csp : ℝ,
    0 < C → 0 < c → 0 < cstar → 0 < Cstar → 0 < csp →
    ∀ π : PassProfile 1 2, ∃ ζ₀ τ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ ζ₀ → 0 < τ → τ ≤ τ₀ →
    ∃ T₀ : ℝ, 0 < T₀ ∧
    ∀ T : ℝ, 0 < T → T ≤ T₀ →
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1 ∧
    ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ d : Tests, d.Valid → d.penProfile = π → d.ζ = ζ → d.τ = τ →
      d.T = T → d.rate = ω → d.δ ≤ δ₀ →
    ∃ (k rOrd l : ℕ) (tOrd tHigh hOrd κ amin Λ S hpath Cflow m₀ b₀ : ℝ),
      2 ≤ rOrd ∧ 1 ≤ l ∧ rOrd ≤ k ∧ 2 * l ≤ k ∧
      0 < tOrd ∧ 0 < tHigh ∧ 0 < hOrd ∧ 0 < κ ∧ 0 < amin ∧ 0 < Λ ∧ 0 < S ∧
      0 < hpath ∧ 0 < Cflow ∧ 0 < m₀ ∧ 1 ≤ b₀ ∧
    ∀ (R : ℕ) [NeZero R], 100 * (k + 1) ≤ R →
    ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U → IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
    ∀ b : ℝ, b₀ ≤ b →
    let G := fun q => S * spinEnergy d U q
    -- strict tests at a running field
    (∀ q : Config (Site R R) n, Ecut ω q ≤ 6 * T → ∀ e : Bond R, d.δ ≤ chord q e →
      ∀ y, y = e.1 ∨ y = e.tip →
      let good : Set (Sph n) := {z |
        flowFirst (logMoveCutoff y rOrd) (spinEnergy d U) q z ≤ 0 ∧
        flowSecond (logMoveCutoff y rOrd) (spinEnergy d U) q z ≤ -4 * hOrd}
      MeasurableSet good ∧ ENNReal.ofReal m₀ ≤ sphUnif n good) ∧
    (∀ q : Config (Site R R) n, Ecut ω q ≤ 6 * T → ∀ x, 3 * T < weightedEnergy ω q x →
      ∃ y ∈ ball x k, amin ≤ squarePower q y l ∧ squarePower q y l ≤ 10 * T ∧
        squarePower q y (4 * l) ≤ Λ * squarePower q y l ∧
        let good : Set (Sph n) := {z |
          flowFirst (massMoveCutoff y l) G q z ≤ 0 ∧
          flowSecond (massMoveCutoff y l) G q z ≤ -4 * (κ * squarePower q y l)}
        MeasurableSet good ∧ ENNReal.ofReal m₀ ≤ sphUnif n good) ∧
    -- weak tests at any field of the chart
    ∀ q ∈ chart (n := n) τ, ∀ (y : Site R R) (high : Bool),
      let r := if high then 2 * l else rOrd
      let η := if high then massMoveCutoff y l else logMoveCutoff y rOrd
      let H := if high then G else spinEnergy d U
      let h₀ := if high then κ * squarePower q y l else hOrd
      let t₀ := if high then tHigh else tOrd
      (∀ e : Bond R, e.1 ∈ ball y r ∨ e.tip ∈ ball y r → chord q e ≤ τ / 8) →
      (high = true → amin / 2 ≤ squarePower q y l ∧ squarePower q y l ≤ 12 * T ∧
        squarePower q y (4 * l) ≤ 2 * Λ * squarePower q y l) →
      ∀ z : Sph n, flowFirst η H q z ≤ b ^ (-1 / 2 : ℝ) → flowSecond η H q z ≤ -2 * h₀ →
      ∀ Q : ℝ → Config (Site R R) n, IsProjectedPath η z q Q →
        (∀ t, 0 ≤ t → t ≤ 1 →
          spinEnergy d U (Q (t₀ * t)) - spinEnergy d U q ≤
            Cflow * b ^ (-1 / 2 : ℝ) * t - hpath * t ^ 2 ∧
          ∀ x, ‖(Q (t₀ * t) x : Amb n) - q x‖ ≤ τ / 64) ∧
        spinEnergy d U (Q t₀) - spinEnergy d U q ≤ -hpath / 2 ∧
        PathRise d q (fun t => Q (t₀ * t)) ∧
        if high then decreasesCertificate ω (2 * r + 1) (ball y r) q (Q t₀)
        else localPowerVariation q (Q t₀) (ball y r) ≤ T / 8

/-- The same two levels for the first stage and every n≥3, P2:L1583–1598. No statement of the
file covers the initial flows after their trace bound. -/
def CompactInitialFlowTests.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ (k : ℕ) (t₀ h₀ Cflow m₀ b₀ : ℝ), 2 ≤ k ∧ 0 < t₀ ∧ 0 < h₀ ∧ 0 < Cflow ∧ 0 < m₀ ∧ 1 ≤ b₀ ∧
    ∀ (R : ℕ) [NeZero R], 100 * (k + 1) ≤ R →
    ∀ (e : Bond R) (q : Config (Site R R) n) (y : Site R R), y = e.1 ∨ y = e.tip →
      let η := logMoveCutoff y k
      (δ ≤ chord q e →
        let good : Set (Sph n) := {z |
          flowFirst η (torusEnergy 1) q z ≤ 0 ∧ flowSecond η (torusEnergy 1) q z ≤ -4 * h₀}
        MeasurableSet good ∧ ENNReal.ofReal m₀ ≤ sphUnif n good) ∧
      ∀ b : ℝ, b₀ ≤ b → ∀ z : Sph n,
        flowFirst η (torusEnergy 1) q z ≤ b ^ (-1 / 2 : ℝ) →
        flowSecond η (torusEnergy 1) q z ≤ -2 * h₀ →
        ∀ Q : ℝ → Config (Site R R) n, IsProjectedPath η z q Q →
          (∀ t, 0 ≤ t → t ≤ 1 → torusEnergy 1 (Q (t₀ * t)) - torusEnergy 1 q ≤
            Cflow * b ^ (-1 / 2 : ℝ) * t - h₀ * t₀ ^ 2 / 2 * t ^ 2) ∧
          torusEnergy 1 (Q t₀) - torusEnergy 1 q ≤ -h₀ * t₀ ^ 2 / 4

end
end SigmaModel
