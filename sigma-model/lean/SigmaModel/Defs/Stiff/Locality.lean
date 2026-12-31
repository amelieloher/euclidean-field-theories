module

public import SigmaModel.Defs.Stiff.Expansion
public import SigmaModel.Statements.Stiff.Taylor

/-!
# p.grad.regular: two coarse fields and the interpolation between them
P2:L2643–2646, L2679–2694. The fields may differ far from a label, and they need not be joined by
a path in the chart. Both fields receive the same increment before the normalisation, so that the
interpolation is a family with parameters in the sense of `EuclidFamily`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace SigmaModel.Stiff

open SigmaModel.Compact

noncomputable section

variable {g : Grid} {d : ℕ}

/-- The loss from the derivatives of the coordinate cutoff. It occurs only if a fine coordinate at
a label lies outside the region where the cutoff is the identity. P2:L2645. -/
def cutLoss {m : ℕ} (τ : ℝ) (z : EuclidCoords g.X d) (I : Fin m → g.X ⊕ g.Y) : ℝ := by
  classical
  exact if ∃ x, (∃ i, I i = .inl x) ∧ τ/32 ≤ ‖euclidSite z x‖ then (τ^m)⁻¹ else 1

/-- The squares of the fine coordinates seen from the block Y. -/
def siteWeight (rate : ℝ) (z : EuclidCoords g.X d) (Y : g.Y) : ℝ :=
  1 + ∑ x, Real.exp (-rate * siteDist Y (g.index x)) * ‖euclidSite z x‖^2

/-- Distance of a block to the set where the two fields differ. For equal fields the value is
zero, and no decay is asserted. P2:L2679, L2684. -/
def changedDist {R n : ℕ} (V V' : Config (Site R R) n) (Y : Site R R) : ℝ :=
  ⨅ Z : {Z // V Z ≠ V' Z}, (siteDist Y Z.1 : ℝ)

/-- The second frame is the short transport of the first wherever the two predictions are not
antipodal. Such a frame exists by `ConditionalFrameTransport`. P2:L2538, L2684. -/
def ConditionalData.MatchedFrames (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Frame d g.X) : Prop :=
  ∀ x, -1 < inner ℝ (D.pred V₀ x) (D.pred V₁ x) →
    ∀ u, E₁ x u = transport (D.pred V₀ x) (D.pred V₁ x) (E₀ x u)

/-- A function of the fine and the coarse field, composed with the spins q(V', z). -/
def ConditionalData.spinLift (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (F : Config g.X (d+1) × Config g.Y (d+1) → ℝ)
    (V' : Config g.Y (d+1)) (z : EuclidCoords g.X d) : ℝ :=
  normalizedExtension (fun q => F (q, V')) (D.q V' (D.localFrame V E V') z)

/-- Size through order eight and agreement through order seven of the joint derivatives, in block
units. `HistoryControl` is of this form for log Z. -/
def FieldControl (τ : ℝ) (F : Config g.X (d+1) × Config g.Y (d+1) → ℝ) (X Y rate : ℝ) : Prop :=
  let S : Set (Config g.X (d+1) × Config g.Y (d+1)) := chart τ ×ˢ chart (4*τ)
  Hist.SmoothOn F S ∧
  ∀ r ∈ S, ∀ m : ℕ, 1 ≤ m → m ≤ 8 → ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb (d+1)),
    (∀ i, ‖v i‖ ≤ 1) →
    |Hist.jointJet F r I v| ≤ X * Real.exp (-rate * diameter (blockLabel g ∘ I)) ∧
    (m ≤ 7 → ∀ r' ∈ S, ∀ i l,
      (∀ k, siteDist (blockLabel g k) (blockLabel g (I i)) ≤ l →
        joinState r k = joinState r' k) →
      |Hist.jointJet F r I v - Hist.jointJet F r' I v| ≤ Y * Real.exp (-rate * l))

/-- Labels of the interpolated family: the interpolation itself, and the components of a common
increment of the two fields. -/
abbrev PairLabel (g : Grid) (d : ℕ) := Option (g.Y × Fin (d+1))

def pairPoint (g : Grid) (d : ℕ) (t : ℝ) : PairLabel g d → ℝ := fun o => o.elim t fun _ => 0

/-- The field with the increment, before the normalisation. P2:L2681. -/
def shiftedField (V : Config g.Y (d+1)) (θ : PairLabel g d → ℝ) : g.Y → Amb (d+1) :=
  (fun Y => (V Y : Amb (d+1))) + coordField (fun c => θ (some c))

/-- Interpolation between two coarse fields with common increments. P2:L2538–2540, L2681. -/
def ConditionalData.pairFamily (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Frame d g.X) (N : Option ℕ) (θ : PairLabel g d → ℝ) (z : EuclidCoords g.X d) : ℝ :=
  normalizedExtension (fun W₀ => normalizedExtension (fun W₁ =>
    D.interpolate W₀ W₁ (D.localFrame V₀ E₀ W₀) (D.localFrame V₁ E₁ W₁) N (θ none) z)
      (shiftedField V₁ θ)) (shiftedField V₀ θ)

/-- The penalty and the wall in `ConditionalData.interpolate`, with common increments. -/
def ConditionalData.pairPenalty (D : ConditionalData g d) (V₀ V₁ : Config g.Y (d+1))
    (E₀ E₁ : Frame d g.X) (N : ℕ) (θ : PairLabel g d → ℝ) (z : EuclidCoords g.X d) : ℝ :=
  normalizedExtension (fun W₀ => normalizedExtension (fun W₁ =>
    ∑ x, let v := (1-θ none) • D.centreCoord W₀ (D.localFrame V₀ E₀ W₀) x +
           θ none • D.centreCoord W₁ (D.localFrame V₁ E₁ W₁) x
         let s := radialChord D.radial (euclidSite z x) v
         penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut N s / D.b)
      (shiftedField V₁ θ)) (shiftedField V₀ θ)

/-- Moments of the mixed derivatives of an interpolated function under the law μ. Those which
contain one derivative in the interpolation decay also in the distance to the changed set.
P2:L2643–2646, L2690–2694. -/
def PairJetBounds (V₀ V₁ : Config g.Y (d+1))
    (F : (PairLabel g d → ℝ) → EuclidCoords g.X d → ℝ) (t : ℝ)
    (μ : Measure (EuclidCoords g.X d)) (p : ℝ≥0) (X Y rate : ℝ) : Prop :=
  ∀ (J : List (g.Y × Fin (d+1))) (C : List (EuclidCoord g.X d)), 1 ≤ J.length + C.length →
    let ls := J.map Prod.fst ++ C.map fun c => g.index c.1
    (J.length + C.length ≤ 8 →
      let f := euclidJet F (J.map some) C (pairPoint g d t)
      MemLp f (p : ℝ≥0∞) μ ∧ ∀ Y₁ ∈ ls, ∀ Y₂ ∈ ls,
        euclidLp μ p f ≤ X * Real.exp (-rate * siteDist Y₁ Y₂)) ∧
    (J.length + C.length ≤ 7 →
      let f := euclidJet F (none :: J.map some) C (pairPoint g d t)
      MemLp f (p : ℝ≥0∞) μ ∧ ∀ Y₁ ∈ ls, ∀ Y₂ ∈ ls, ∀ Y₃ ∈ ls,
        euclidLp μ p f ≤ Y * Real.exp (-rate * (siteDist Y₁ Y₂ + changedDist V₀ V₁ Y₃)))

end
end SigmaModel.Stiff
