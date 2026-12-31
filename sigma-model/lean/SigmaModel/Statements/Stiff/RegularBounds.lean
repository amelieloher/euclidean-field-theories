module

public import SigmaModel.Statements.Stiff.Taylor
public import SigmaModel.Statements.Stiff.Regular

/-!
# u.clk.rotation-subtract, p.grad.regular/size, p.grad.regular/agreement
P2:L2643–2668,L2679–2706. The highest derivative's coefficient is separated
from the constants that only use lower derivatives.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped ContDiff

namespace SigmaModel

/-- P2:L2643–2668, L2679–2706. The constants multiplying the highest input bound precede L.
The error Cbullet τ is absorbed only after all five derivative bounds. There is one estimate
for the four lowest orders. The estimate holds at every output rate below `rate₀`, so that
one rate serves the Schur error, this bound and the agreement; the constant Cschur of the
Schur error is given before the constants which depend on it. -/
def RegularSizeEstimate.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∃ rate₀ : ℝ, 0 < rate₀ ∧
  ∀ rate : ℝ, 0 < rate → rate ≤ rate₀ →
  ∀ csp : ℝ, 0 < csp → 4*csp < rate →
  ∃ Ctop : ℝ, 0 < Ctop ∧
  ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ m : ℕ, 4 ≤ m → m ≤ 8 →
    ∀ lower : ℕ → ℝ, (∀ k, 4 ≤ k → k < m → 0 < lower k) →
    ∃ Clower : ℝ, 0 < Clower ∧
    ∀ M : ℕ → ℝ, (∀ k, 0 < M k) →
      (∀ k, 4 ≤ k → k < m → M k = lower k) →
    ∀ M' p Cc ac Cschur : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac → 0 < Cschur →
    ∀ trunc : PassProfile (1/32) (1/16), ∀ radial : PassProfile (1/4) (1/2),
    ∃ Cbullet τ₀ σ₀ : ℝ, 0 < Cbullet ∧ 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
    ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
    ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
    ∃ b₀ Chist chist : ℝ, 1 ≤ b₀ ∧ 0 < Chist ∧ 0 < chist ∧
    ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
      D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial → b₀ ≤ D.b →
      D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
      ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 →
        D.outputRegular θ → ∀ K' : Matrix g.Y g.Y ℝ,
        IsScalarHessian (D.output θ) K' →
        (∀ Y Z, |(θ • K' - GridSchur g φ D.incoming.K) Y Z| ≤
          Cschur / D.b * Real.exp (-rate*siteDist Y Z)) →
        ∀ k, 1 ≤ k → max 4 k = m →
        ∀ V ∈ chart tests.τ, ∀ (I : Fin k → g.Y) (v : Fin k → Amb (d+1)),
          (∀ i, ‖v i‖ ≤ 1) →
          |jet (remainder K' (D.output θ)) V I v| ≤
            2*(Clower+Ctop*M m*(L : ℝ)^(3-(m : ℤ))+
              Cbullet*tests.τ+Chist*Real.exp (-chist*D.b)) *
                Real.exp (-rate*diameter I)

/-- Agreement prefactor grows sublinearly with M' through order seven,
so the induction can choose M' before all the radii. The eighth-order
polynomial loss is independent of the input p (P2:L2695–2706). The share of the
Schur constant Cschur is at most Cschur/b and is absorbed by b₀; the estimate holds at
every output rate below `rate₀`. -/
def RegularAgreementEstimate.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∃ rate₀ : ℝ, 0 < rate₀ ∧
  ∀ rate : ℝ, 0 < rate → rate ≤ rate₀ →
  ∀ csp : ℝ, 0 < csp → 4*csp < rate →
  ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ k, 0 < M k) →
  ∃ C : ℝ, ∃ p₀ : ℕ, 0 < C ∧ 0 < p₀ ∧
  ∀ M' p Cc ac Cschur : ℝ, 0 < M' → 0 < p → 0 < Cc → 0 < ac → 0 < Cschur →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ C₈ : ℝ, 1 ≤ b₀ ∧ 0 < C₈ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → D.outputRegular θ →
    ∀ K' : Matrix g.Y g.Y ℝ,
      IsScalarHessian (D.output θ) K' →
      (∀ Y Z, |(θ • K' - GridSchur g φ D.incoming.K) Y Z| ≤
        Cschur / D.b * Real.exp (-rate*siteDist Y Z)) →
      (∀ V ∈ chart tests.τ, ∀ m, 1 ≤ m → m ≤ 8 →
        ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) →
        |jet (remainder K' (D.output θ)) V I v| ≤ M (max 4 m)*Real.exp (-rate*diameter I)) →
      ∀ V ∈ chart tests.τ, ∀ V' ∈ chart tests.τ, ∀ m, 1 ≤ m → m ≤ 8 →
      ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) →
      ∀ i l, (∀ Y, siteDist Y (I i) ≤ l → V Y = V' Y) →
      |jet (remainder K' (D.output θ)) V I v -
        jet (remainder K' (D.output θ)) V' I v| ≤
        Real.exp (-rate*l/2) * (if m < 8 then C*Real.sqrt (1+M') else C₈*D.b^p₀)

end SigmaModel
