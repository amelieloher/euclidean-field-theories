module

public import SigmaModel.Statements.Replace.Filling

/-!
# u.cpt.replace/fill-saving, l.cpt.replace (P2:L1267–1273, L1400–1457)
The multiplicative coefficient of the annular recurrence precedes all
regularity and penalty parameters. Only the additive error uses them.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

noncomputable section

/-- P2:L1447–1450. -/
def replacementPsi (C₀ X : ℝ) : ℝ :=
  min (C₀ * X / (1+C₀)) (C₀ * (X^(1/2:ℝ) + X^(3/5:ℝ)))

/-- P2:L1400–1404, also used independently at P2:L1681–1683.
Return the one changed site, as needed for the weighted-sum variation. -/
def CompactReplaceSingleSite.Stmt : Prop :=
  ∀ M : ℝ, 10 < M → ∀ CL cr agr : ℝ, 0 < CL → 0 < cr → 0 < agr →
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ 1 → 0 < τ → τ < 1 →
    ∃ u₀ δ₀ : ℝ, 0 < u₀ ∧ 0 < δ₀ ∧
    ∀ R : ℕ, ∀ [NeZero R], ∀ P : Problem R,
      P.Regular CL cr agr → P.Local → P.d.ζ = ζ → P.d.τ = τ →
      P.u ≤ u₀ → P.d.δ ≤ δ₀ → ¬ P.Stationary →
    ∃ y ∈ ball P.x (radius (6/P.u)), ∃ q' : Config (Site R R) 3,
      (∀ z ≠ y, q' z = P.q z) ∧ q' ∈ chart (τ / 8) ∧
      spinEnergy P.d P.U q' ≤ spinEnergy P.d P.U P.q - P.d.δ^20 ∧
      ‖(q' y : Amb 3) - P.q y‖ ≤ P.d.δ^10 ∧
      (∀ e ∈ touchingBonds ({y} : Finset (Site R R)), chord q' e ≤ M * P.u) ∧
      (∀ z ∉ ball P.x (radius (4*P.u^(-5/4:ℝ))), q' z = P.q z) ∧
      (∀ e ∈ touchingBonds (ball P.x (radius (4*P.u^(-5/4:ℝ)))),
        chord q' e ≤ M * P.u)

/-- P2:L1406–1449. The sparse defect is immaterial in this step. The additive error
and the threshold on u precede the bound on s₀ (P2:L986, L1686, L2885); only the
threshold on δ depends on that bound, through the crude increment (P2:L1425–1431). -/
def CompactReplacementAnnular.Stmt : Prop :=
  ∀ M : ℝ, 10 < M → CompactReplaceFillAt (M/4) →
    ∀ c C rate : ℝ, 0 < c → 0 < C → 0 < rate →
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ CL cr agr : ℝ, 0 < CL → 0 < cr → 0 < agr →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ 1 → 0 < τ → τ ≤ τ₀ →
    ∃ B u₀ : ℝ, 0 < B ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
    ∀ A : ℝ, 0 < A → ∀ D : ℕ,
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ R : ℕ, ∀ [NeZero R], ∀ P : Problem R,
      IsQuadratic c C rate P.K → P.Regular CL cr agr → P.Local →
      P.d.ζ = ζ → P.d.τ = τ → P.u ≤ u₀ → P.d.δ ≤ δ₀ →
      (P.s₀ : ℝ) ≤ A * (1+|Real.log P.d.δ|)^D →
      ¬ P.Improves M →
      ∀ l : ℝ, 8/P.u ≤ l → l ≤ P.u^(-5/4:ℝ) →
        P.F l ≤ replacementPsi C₀ (P.F (4*l)) + B * P.u^(1/4:ℝ)

/-- P2:L1450–1456. The logarithmic contraction is chosen before α,
and the upper bound on u can depend on the local additive error. -/
def CompactReplacementUpper.Stmt : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    (∀ X : ℝ, 0 < X →
      Real.log (1 + replacementPsi C₀ X) ≤ r * Real.log (1+X)) ∧
    ∀ α : ℝ, 0 < α → 2*α < 1/4 →
      2*α < Real.log (1/r)/(4*Real.log 4) →
    ∀ B : ℝ, 0 < B → ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
    ∀ R : ℕ, ∀ [NeZero R], ∀ P : Problem R, P.Local → P.u ≤ u₀ →
      (∀ l : ℝ, 8/P.u ≤ l → l ≤ P.u^(-5/4:ℝ) →
        P.F l ≤ replacementPsi C₀ (P.F (4*l)) + B * P.u^(1/4:ℝ)) →
      P.F (8/P.u) ≤ P.u^α

/-- Replacement, P2:L1267–1273. The auxiliary constants in P2:L1370–1379 and
L1443–1456 are chosen before the L-dependent bounds. The threshold u₀ (c_L of the paper)
precedes the constants of the polynomial bound on s₀ of P2:L986: the paper takes T
below u₀ (P2:L1686), then σ, and s₀ depends on σ (P2:L2885). -/
def CompactReplacementAt (M : ℝ) : Prop :=
  ∀ c C rate : ℝ, 0 < c → 0 < C → 0 < rate →
    ∃ C₀ r α : ℝ, 0 < C₀ ∧ 0 < r ∧ r < 1 ∧ 0 < α ∧
      2*α < 1/4 ∧ 2*α < Real.log (1/r)/(4*Real.log 4) ∧
    ∃ (k m l₀ : ℕ) (ε : ℝ), 2 ≤ k ∧ 16 ≤ m ∧ 64 ≤ l₀ ∧ 0 < ε ∧
    ∀ CL cr agr : ℝ, 0 < CL → 0 < cr → 0 < agr →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ 1 → 0 < τ → τ ≤ τ₀ →
    ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
    ∀ A : ℝ, 0 < A → ∀ D : ℕ,
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ R : ℕ, ∀ [NeZero R], ∀ P : Problem R,
      P.Quadratic c C rate ε → P.Regular CL cr agr → P.Local →
      P.d.ζ = ζ → P.d.τ = τ → P.u ≤ u₀ → P.d.δ ≤ δ₀ →
      (P.s₀ : ℝ) ≤ A * (1+|Real.log P.d.δ|)^D →
      P.Improves M

/-- P2:L1267–1273. -/
def CompactReplacement.Stmt : Prop := ∃ M : ℝ, 10 < M ∧ CompactReplacementAt M

end
end SigmaModel
