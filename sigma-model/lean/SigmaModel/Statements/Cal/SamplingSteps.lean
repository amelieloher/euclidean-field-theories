module

public import SigmaModel.Statements.Cal.Sampling

/-!
# l.cal.sampling/fill in two pieces, P2:L4567,L4596–4604
First the geometry: a positive lower bound for the normaliser and a Borel filling of
positive weight. Then the Borel sampler of the piece law which is admissible at every seed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Cal

noncomputable section

/-- Filling with room (P2:L4596–4602): on admissible boundaries the normaliser is bounded
below and one Borel filling has positive piece weight. The threshold for K follows the face
chord constant. -/
def CalPieceGeometry.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ aMin : ℝ, 8 < aMin ∧ ∀ a₂ ≥ aMin,
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ cut : PassProfile 1 2,
    ∃ cK : ℝ, 0 < cK ∧
    ∀ a b : ℕ, K ≤ a → a ≤ 2*K → (b = 0 ∨ K ≤ b ∧ b ≤ 2*K) →
      (∀ v : Config (Cal.boundary a b) n, boundaryAdmissible K v →
        cK ≤ pieceZ K a₂ cut v ∧ pieceZ K a₂ cut v ≤ 1) ∧
      ∃ g : Config (Cal.boundary a b) n → Config (Box a b) n, Measurable g ∧
        ∀ v, boundaryAdmissible K v → 0 < pieceWeight K a₂ cut (fill v (g v))

/-- The piece law has a Borel sampler from one uniform seed which keeps the boundary values
and has positive weight at every seed: on the null set of bad seeds the given filling is used.
P2:L4567, L4604. -/
def CalPieceSampler.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (a b K : ℕ) (a₂ : ℝ) (cut : PassProfile 1 2),
    ∀ g : Config (Cal.boundary a b) n → Config (Box a b) n, Measurable g →
    ∃ f : Config (Cal.boundary a b) n × unitInterval → Config (Box a b) n,
      Measurable f ∧
      ∀ v : Config (Cal.boundary a b) n, boundaryAdmissible K v → 0 < pieceZ K a₂ cut v →
        0 < pieceWeight K a₂ cut (fill v (g v)) →
        ((volume : Measure unitInterval).map fun u => f (v,u)) = pieceLaw K a₂ cut v ∧
        ∀ u, (∀ x : Cal.boundary a b, f (v,u) x.val = v x) ∧
          0 < pieceWeight K a₂ cut (f (v,u))

end
end SigmaModel
