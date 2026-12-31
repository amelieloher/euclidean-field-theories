module

public import SigmaModel.Defs.Stiff.Locality
public import SigmaModel.Statements.Stiff.Regular

/-!
# p.grad.regular: mixed derivatives of the regular potential
P2:L2643–2646, L2679–2694. Size through order eight at one field and comparison through order seven
at two fields, at every value of the fine coordinates. All constants come before the radii: the
derivatives of the cutoff appear in the factor `cutLoss`, which the tail of the law absorbs. The
size is also the source of `RegularDerivatives` and of `RegularScaledTaylor`.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Stiff
open scoped ContDiff

namespace SigmaModel

noncomputable section

/-- P2:L2465, L2643. A function of the two fields with bounded joint derivatives keeps its size
and its decay after the composition with q(V', z). Each derivative in V' attaches a fine site to
its label by the decay of the prediction, and a derivative in z acts at its own site only. -/
def SpinLiftJets.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c B a : ℝ, 0 < c → 0 < B → 0 < a →
  ∀ trunc : PassProfile (1/32) (1/16), ∀ rate₁ : ℝ, 0 < rate₁ →
  ∃ rate : ℝ, 0 < rate ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀,
  ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ g : Grid, g.L = L → g.Legal → ∀ D : ConditionalData g d, IsBump D.φ → D.trunc = trunc →
    0 < D.tests.τ → D.tests.τ ≤ τ₀ → D.Precision c B a →
    ∀ (F : Config g.X (d+1) × Config g.Y (d+1) → ℝ) (X Y : ℝ), 0 ≤ X →
      FieldControl D.tests.τ F X Y rate₁ →
    ∀ V ∈ chart (2*D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
    ∀ z : EuclidCoords g.X d, ∀ m : ℕ, 1 ≤ m → m ≤ 8 →
    ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
      (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
      |conditionalJet (D.spinLift V E F) V z I v| ≤
        C * X * cutLoss D.tests.τ z I * Real.exp (-rate * diameter (blockLabel g ∘ I))

/-- P2:L2684–2688. The predictions, the matched frames and their derivatives at two fields, at a
fine site whose block lies at distance r from the changed set. At order zero a changed spin differs
by at most 4τ times the length of a path back to agreement, which the prediction tail sums. -/
def FrameFieldDifference.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c B a : ℝ, 0 < c → 0 < B → 0 < a →
  ∃ rate : ℝ, 0 < rate ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀,
  ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ g : Grid, g.L = L → g.Legal → ∀ D : ConditionalData g d, IsBump D.φ →
    0 < D.tests.τ → D.tests.τ ≤ τ₀ → D.Precision c B a →
    ∀ V₀ ∈ chart (2*D.tests.τ), ∀ V₁ ∈ chart (2*D.tests.τ),
    ∀ E₀ E₁ : Frame d g.X, Stiff.IsFrame (D.pred V₀) E₀ → Stiff.IsFrame (D.pred V₁) E₁ →
    D.MatchedFrames V₀ V₁ E₀ E₁ →
    ∀ x : g.X, let r := changedDist V₀ V₁ (g.index x)
      (0 < r → ‖D.pred V₁ x - D.pred V₀ x‖ ≤ C * D.tests.τ * Real.exp (-rate * r) ∧
        ∀ u : Amb d, ‖E₁ x u - E₀ x u‖ ≤ C * D.tests.τ * Real.exp (-rate * r) * ‖u‖) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ 8 → ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) →
        let near := ∑ i, (siteDist (g.index x) (I i) : ℝ)
        (‖jet (fun V' => D.pred V' x) V₁ I v‖ ≤ C * Real.exp (-rate * near) ∧
          ‖jet (fun V' => D.pred V' x) V₁ I v - jet (fun V' => D.pred V' x) V₀ I v‖ ≤
            C * Real.exp (-rate * (r + near))) ∧
        ∀ u : Amb d, ‖u‖ ≤ 1 →
          ‖jet (fun V' => D.localFrame V₁ E₁ V' x u) V₁ I v‖ ≤ C * Real.exp (-rate * near) ∧
          ‖jet (fun V' => D.localFrame V₁ E₁ V' x u) V₁ I v -
            jet (fun V' => D.localFrame V₀ E₀ V' x u) V₀ I v‖ ≤
            C * Real.exp (-rate * (r + near))

/-- P2:L2684–2691. The composition at two fields. In the ball of half the distance to the changed
set the two spin fields are close, so one is changed along short arcs into the other there, within
the margin between τ/2 and τ. One extra derivative bounds the change, and then the agreement
clause of `FieldControl` applies. The bound is linear in the constant Y of that clause. -/
def SpinLiftDifference.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c B a : ℝ, 0 < c → 0 < B → 0 < a →
  ∀ trunc : PassProfile (1/32) (1/16), ∀ rate₁ : ℝ, 0 < rate₁ →
  ∃ rate : ℝ, 0 < rate ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀,
  ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ g : Grid, g.L = L → g.Legal → ∀ D : ConditionalData g d, IsBump D.φ → D.trunc = trunc →
    0 < D.tests.τ → D.tests.τ ≤ τ₀ → D.Precision c B a →
    ∀ (F : Config g.X (d+1) × Config g.Y (d+1) → ℝ) (X Y : ℝ), 0 ≤ X → 0 ≤ Y →
      FieldControl D.tests.τ F X Y rate₁ →
    ∀ V₀ ∈ chart (2*D.tests.τ), ∀ V₁ ∈ chart (2*D.tests.τ),
    ∀ E₀ E₁ : Frame d g.X, Stiff.IsFrame (D.pred V₀) E₀ → Stiff.IsFrame (D.pred V₁) E₁ →
    D.MatchedFrames V₀ V₁ E₀ E₁ →
    ∀ z : EuclidCoords g.X d, ∀ m : ℕ, 1 ≤ m → m ≤ 7 →
    ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
      (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ i,
      |conditionalJet (D.spinLift V₁ E₁ F) V₁ z I v -
        conditionalJet (D.spinLift V₀ E₀ F) V₀ z I v| ≤
        C * (X+Y) * cutLoss D.tests.τ z I * Real.exp (-rate *
          (diameter (blockLabel g ∘ I) + changedDist V₀ V₁ (blockLabel g (I i))))

/-- P2:L2443, L2465. The incoming energy with the noise term, as a function of both fields. The
quadratic part has a decaying kernel with zero row sums, and the noise term couples the spins of
one block only. The agreement constant is linear in M'. -/
def RegularFieldControl.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c B csp : ℝ, 0 < c → 0 < B → 0 < csp →
  ∀ L : ℕ, 10 ≤ L → 8 ≤ L*csp → ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ g : Grid, g.L = L → g.Legal → ∀ D : ConditionalData g d, IsBump D.φ →
    0 < D.tests.τ → D.tests.τ ≤ τ₀ → IsQuadratic c B csp D.incoming.K →
    ∀ M' p : ℝ, 0 < M' → Pred.StepRegular D.tests.τ csp D.b M M' p D.incoming.U D.incoming.K →
      FieldControl D.tests.τ (fun r => D.incoming.U r.1 + g.Wzero D.φ r.1 r.2) C (C*(1+M')) 1

/-- P2:L2643–2646. All mixed derivatives of the regular potential through order eight, at every
value of the fine coordinates. The weight comes from the quadratic term, whose frames move with the
coarse field. Sources: `SpinLiftJets`, `RegularFieldControl`. -/
def RegularPotentialJets.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c B a : ℝ, 0 < c → 0 < B → 0 < a →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ g : Grid, g.L = L → g.Legal → ∀ D : ConditionalData g d, IsBump D.φ → D.trunc = trunc →
    0 < D.tests.τ → D.tests.τ ≤ τ₀ → (D.tests.τ^2)⁻¹ ≤ D.b →
    D.Precision c B a → IsQuadratic c B csp D.incoming.K →
    ∀ M' p : ℝ, 0 < M' → Pred.StepRegular D.tests.τ csp D.b M M' p D.incoming.U D.incoming.K →
    ∀ V ∈ chart (2*D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
    ∀ z : EuclidCoords g.X d, ∀ m : ℕ, 1 ≤ m → m ≤ 8 →
    ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
      (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ i,
      |conditionalJet (D.family V E none) V z I v| ≤
        C * cutLoss D.tests.τ z I * siteWeight rate z (blockLabel g (I i)) *
          Real.exp (-rate * diameter (blockLabel g ∘ I))

/-- P2:L2679–2691. The same derivatives at two fields, with matched frames and at the same fine
coordinates. The constant is linear in the incoming agreement bound M'. Sources:
`SpinLiftDifference`, `RegularFieldControl`, `FrameFieldDifference`. -/
def RegularPotentialDifference.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c B a : ℝ, 0 < c → 0 < B → 0 < a →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ g : Grid, g.L = L → g.Legal → ∀ D : ConditionalData g d, IsBump D.φ → D.trunc = trunc →
    0 < D.tests.τ → D.tests.τ ≤ τ₀ → (D.tests.τ^2)⁻¹ ≤ D.b →
    D.Precision c B a → IsQuadratic c B csp D.incoming.K →
    ∀ M' p : ℝ, 0 < M' → Pred.StepRegular D.tests.τ csp D.b M M' p D.incoming.U D.incoming.K →
    ∀ V₀ ∈ chart (2*D.tests.τ), ∀ V₁ ∈ chart (2*D.tests.τ),
    ∀ E₀ E₁ : Frame d g.X, Stiff.IsFrame (D.pred V₀) E₀ → Stiff.IsFrame (D.pred V₁) E₁ →
    D.MatchedFrames V₀ V₁ E₀ E₁ →
    ∀ z : EuclidCoords g.X d, ∀ m : ℕ, 1 ≤ m → m ≤ 7 →
    ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)),
      (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) → ∀ i,
      |conditionalJet (D.family V₁ E₁ none) V₁ z I v -
        conditionalJet (D.family V₀ E₀ none) V₀ z I v| ≤
        C * (1+M') * cutLoss D.tests.τ z I * siteWeight rate z (blockLabel g (I i)) *
          Real.exp (-rate *
            (diameter (blockLabel g ∘ I) + changedDist V₀ V₁ (blockLabel g (I i))))

end
end SigmaModel
