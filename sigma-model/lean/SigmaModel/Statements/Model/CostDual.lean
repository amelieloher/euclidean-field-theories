module

public import SigmaModel.Statements.Model.Basic

/-!
# u.model.cost-dual

The conditional and torus rotation costs (L369–L402, L4721–L4749).
Used by t.cost and p.cost.forms, which supply the skew generator and weight β/h².
Positive-penalty attainment and duality use b.hilbert-residual on the closed exterior
graph. The case h = ∞ is stated by the infimum, and its attainment is not used.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- Finite-penalty attainment and smooth dual tests. The supremum is stated before
division by volume, with reciprocal penalty and the two-form half-factor.
Use Bg.ResidualUnique and Bg.ResidualSquares. -/
def RotCostDual.Stmt : Prop :=
  ForFiniteSpinLaws fun {ι} [_] [_] {n} ν =>
    0 < Fintype.card ι → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A →
    ∀ w : ℝ, 0 < w →
      (∃ V W, IsCodiff ν V W ∧
        (Fintype.card ι : ℝ) * rotCost ν w A =
          oneFormSq ν (fun q x => rotField A q x - W q x) + w * twoFormSq ν V) ∧
      IsLUB {c : ℝ | ∃ a : SmoothForm ι n,
        c = 2 * (∫ q, ∑ x, inner ℝ (rotField A q x) (a.val q x) ∂ν) -
          oneFormSq ν a.val - w⁻¹ * twoFormSq ν a.ext}
        ((Fintype.card ι : ℝ) * rotCost ν w A)

/-- Torus rotation fields are divergence-free. Their positive-penalty dual is the full
Hodge pairing in the torus part of t.cost (L400–L402, L4737–L4749).
Use the closed form complex. -/
def TorusCostPairing.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (β : ℝ), 0 < β → ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A →
    let ν := torusLaw β R R n
    IsDivergence ν (rotField A) 0 ∧ ∀ w : ℝ, 0 < w →
      (Fintype.card (Site R R) : ℝ) * rotCost ν w A = hodgePairing ν w⁻¹ (rotField A)

end SigmaModel
