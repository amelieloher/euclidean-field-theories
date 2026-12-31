module

public import SigmaModel.Defs.Stiff.Potential
public import SigmaModel.Statements.Compact.Centres
public import SigmaModel.Defs.Hist.Hypotheses

/-!
# Inputs for the conditional step
a.clk.step, p.cpt.inverse, p.grad.regular, P2:L2313–2338, L2440–2482.
The history estimates here are the conclusions of p.hist.log in block units.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ContDiff

namespace SigmaModel.Stiff

open SigmaModel.Compact SigmaModel.Pred

noncomputable section

variable {g : Grid} {d : ℕ}

def blockLabel (g : Grid) : g.X ⊕ g.Y → g.Y := Sum.elim g.index id

def ConditionalData.HistoryDomain (D : ConditionalData g d) :
    Set (Config g.X (d+1) × Config g.Y (d+1)) :=
  chart D.tests.τ ×ˢ chart (4 * D.tests.τ)

def ConditionalData.HistoryControl (D : ConditionalData g d) (C c rate : ℝ) : Prop :=
  Measurable D.Z ∧ Hist.SmoothOn D.Z D.HistoryDomain ∧
  (∀ r ∈ D.HistoryDomain, 0 < D.Z r) ∧
  (∀ r ∈ D.HistoryDomain, ∀ a : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1),
    D.Z (rotConfig a r.1, rotConfig a r.2) = D.Z r) ∧
  ∀ r ∈ D.HistoryDomain, ∀ m (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb (d+1)),
    Hist.admissibleJet I → (∀ j, ‖v j‖ ≤ 1) →
    let f := fun r => Real.log (D.Z r)
    |Hist.jointJet f r I v| ≤ C * Real.exp (-c * D.b - rate * diameter (blockLabel g ∘ I)) ∧
    ∀ r' ∈ D.HistoryDomain, ∀ i l,
      (∀ j, siteDist (blockLabel g j) (blockLabel g (I i)) ≤ l →
        joinState r j = joinState r' j) →
      |Hist.jointJet f r I v - Hist.jointJet f r' I v| ≤
        C * Real.exp (-c * D.b - rate * l)

def ConditionalData.Precision (D : ConditionalData g d) (c B a : ℝ) : Prop :=
  let A := g.A D.φ D.incoming.K
  let P := g.P D.φ D.incoming.K
  A.transpose = A ∧
  (∀ f, c / (g.L : ℝ)^2 * ∑ x, f x^2 ≤ quadratic A f) ∧
  (∀ x, ∑ y, |A x y| * (siteDist x y : ℝ)^2 *
    Real.exp (a * siteDist x y / g.L) ≤ B) ∧
  A * P = (g.Q D.φ).transpose ∧
  (∀ x, ∑ Y, P x Y = 1) ∧
  g.PredictionBound D.φ D.incoming.K a B

/-- Only the supplied minimum relation is used; no global minimizer is selected.
The constants Ader and the history prefactors may depend on the fixed rules. -/
def ConditionalData.Input (D : ConditionalData g d)
    (c B a csp M' p Cc ac Ch ch vh : ℝ) (M Ader : ℕ → ℝ) (j : ℕ) : Prop :=
  g.Legal ∧ IsBump D.φ ∧ D.tests.Valid ∧
  D.Precision c B a ∧
  IsQuadratic c B csp D.incoming.K ∧
  StepRegular D.tests.τ csp D.b M M' p D.incoming.U D.incoming.K ∧
  (D.tests.τ^2)⁻¹ ≤ D.b ∧
  (∃ Sstar, CompactCentreEstimates g D.φ D.incoming D.b D.tests.τ D.tests.kpen
    D.tests.δ D.tests.σ Cc ac Ader j Sstar D.centres) ∧
  D.HistoryControl Ch ch vh

/-- A derivative in any moving gauge at the base point. The affine variations
are only used for their first jets; the actual moving frames have these jets. -/
structure Variation (g : Grid) (d : ℕ) where
  w : g.Y → Amb (d+1)
  frameDot : g.X → Amb d →L[ℝ] Amb (d+1)

def Variation.field (v : Variation g d) (V : Config g.Y (d+1)) (t : ℝ) :
    g.Y → Amb (d+1) :=
  fun Y => (V Y : Amb (d+1)) + t • v.w Y

def Variation.frames (v : Variation g d) (E : Frame d g.X) (t : ℝ) : Frame d g.X :=
  fun x u => E x u + t • v.frameDot x u

def Variation.Valid (v : Variation g d) (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (C rate : ℝ) : Prop :=
  (∀ Y, inner ℝ (V Y : Amb (d+1)) (v.w Y) = 0) ∧
  (∀ x, ‖v.frameDot x‖ ≤ C * D.H (2*rate) v.w x) ∧
  (∀ x u u', inner ℝ (v.frameDot x u) (E x u') +
    inner ℝ (E x u) (v.frameDot x u') = 0) ∧
  ∀ x u, inner ℝ (D.pred V x) (v.frameDot x u) +
    inner ℝ (deriv (fun t =>
      normalizedExtension (fun V' => D.pred V' x) (v.field V t)) 0) (E x u) = 0

def ConditionalData.variationW (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (M : Option ℕ) (v : Variation g d) (z : EuclidCoords g.X d) : ℝ :=
  deriv (fun t => normalizedExtension (fun V' =>
    match M with
    | none => D.W V' (v.frames E t) z
    | some m => D.WM V' (v.frames E t) m z) (v.field V t)) 0

def ConditionalData.velocity (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (v : Variation g d) (r : EuclidCoords g.X d → EuclidTensor g.X d 1)
    (z : EuclidCoords g.X d) (x : g.X) : Amb (d+1) :=
  deriv (fun t => normalizedExtension (fun V' => D.q V' (v.frames E t) z x)
    (v.field V t)) 0 -
    fderiv ℝ (fun u => D.q V E u x) z (fun c => r z (fun _ => c))

/-- The bulk free-energy integrals in the extended chart must be positive
and smooth also at outgoing cutoff zeros (P2:L2481,L2603,L2697). -/
def ConditionalData.outputRegular (D : ConditionalData g d) (θ : ℝ) : Prop :=
  (∀ V ∈ chart (2 * D.tests.τ),
    IntegrableOn (fun q => g.regularIntegrand D.φ D.tests D.b D.incoming.U
      D.centres D.Z q V) (chart D.tests.τ) (productUnif g.X (d+1)) ∧
    0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V) ∧
  ContDiffOn ℝ ∞ (normalizedExtension (D.output θ)) (ambientChart (chart (2*D.tests.τ)))

def poleJet {X : Type} [Fintype X] [DecidableEq X] {d m : ℕ}
    (U : Config X (d+1) → ℝ) : DriftTensor d X m :=
  driftDerivative (fun u => normalizedExtension U (fun x => driftChart (u x)))

def ConditionalData.tensors (D : ConditionalData g d) : DriftTensors d g.X :=
  ⟨D.incoming.K, poleJet D.incoming.U, poleJet D.incoming.U⟩

end
end SigmaModel.Stiff
