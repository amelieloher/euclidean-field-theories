module

public import SigmaModel.Defs.Step.FormalStep

/-! Absolute evaluation and tested spin jets (u.s67.trees, L1962, L2036–L2060). -/

@[expose] public section


namespace SigmaModel

variable {X X' : Type} {n : ℕ}

/-- One scalar monomial before the value sum. -/
noncomputable def Gram.evalSummand (F : Gram X X') (φ : Leg X X' → Amb n)
    (m : Sym2 (Leg X X') →₀ ℕ) : ℝ :=
  MvPowerSeries.coeff m F * m.prod (fun s k => letterEval φ s ^ k)

/-- Absolute evaluation at a field. -/
def Gram.HasEval (F : Gram X X') (φ : Leg X X' → Amb n) : Prop :=
  Summable fun m => |F.evalSummand φ m|

/-- Pointwise absolute evaluation and a common local majorant for the differentiated monomials.
The rotation parameters vary in a neighbourhood of zero with the number of directions fixed. -/
def Gram.HasEvalJets {G : Type} [AddCommGroup G] (F : Gram X X')
    (φ : Config G n → Leg X X' → Amb n) (r : ℕ) (V : Config G n) : Prop :=
  F.HasEval (φ V) ∧ ∀ (j : ℕ) (A : Fin j → G → Skew n),
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : (Sym2 (Leg X X') →₀ ℕ) → ℝ,
      Summable N ∧ ∀ m (z : Fin j → ℝ), ‖z‖ < ε →
        ContDiffAt ℝ r (fun t => F.evalSummand (φ (rotateSpins A t V)) m) z ∧
          ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun t => F.evalSummand (φ (rotateSpins A t V)) m) z‖ ≤ N m

end SigmaModel
