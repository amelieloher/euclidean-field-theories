module

public import SigmaModel.Defs.Gap.Rectangles

/-! # x.gap.rare and annulus predicates, P2:L5912–5959, L5966–6054. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Gap

noncomputable section

variable {X : Type*} [MeasurableSpace X]

def Family.annularTV (F : Family X) : Prop :=
  ∀ A α M : ℝ, 1 ≤ A → 1 ≤ α → 1 ≤ M → ∃ C > (0 : ℝ),
    ∀ j r, 1 ≤ r → ∀ D : Rectangle (F j).w, D.valid →
      D.longest+4*r ≤ (F j).w → (D.longest : ℝ) ≤ A*(r:ℝ)^α →
      jointTV (F j).law D.sites (Finset.univ \ (D.expand r).sites) ≤
        ENNReal.ofReal (C*(r:ℝ)^(-M))

def Family.ratioAt (F : Family X) (α : ℝ) : Prop :=
  ∀ A M : ℝ, 1 ≤ A → 1 ≤ M → ∃ C > (0 : ℝ),
    ∀ j r, 1 ≤ r → ∀ D : Rectangle (F j).w, D.valid →
      D.longest+4*r ≤ (F j).w → (D.longest : ℝ) ≤ A*(r:ℝ)^α →
      ∀ S T : (F j).Sites, S ⊆ D.sites → Disjoint T (D.expand r).sites →
        ∀ q, |(F j).logRatio S T q| ≤ C*(r:ℝ)^(-M)

def Family.polynomialRatio (F : Family X) (α : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C p : ℝ, 0 < C ∧ 0 < p ∧
    ∀ j r, 1 ≤ r → ∀ D : Rectangle (F j).w, D.valid →
      D.longest+4*r ≤ (F j).w → (D.longest : ℝ) ≤ A*(r:ℝ)^α →
      ∀ S T : (F j).Sites, S ⊆ D.sites → Disjoint T (D.expand r).sites →
        ∀ q, Real.exp ((F j).logRatio S T q) ≤ C*(r:ℝ)^p

/-- Entropy in the unprescribed central annulus under either/both assignments. -/
def Family.centralEntropy (F : Family X) (α : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ ε > (0 : ℝ), ∃ r₀ : ℕ, 4 ≤ r₀ ∧
    ∀ j r, r₀ ≤ r → ∀ D : Rectangle (F j).w, D.valid →
      D.longest+4*r ≤ (F j).w → (D.longest : ℝ) ≤ A*(r:ℝ)^α →
      ∀ S T : (F j).Sites, S ⊆ D.sites → Disjoint T (D.expand r).sites →
        ∀ q, entropy (marginal ((F j).given (S ∪ T) q) (D.central r))
          (marginal (F j).law (D.central r)) ≤ ENNReal.ofReal (ε*r)

def Rectangle.expandAxes {w : ℕ} (D : Rectangle w) (u v : ℕ) : Rectangle w :=
  ⟨D.origin - ((u : ZMod w), (v : ZMod w)), D.width+2*u, D.height+2*v⟩

/-- P0 of P2:L5922, where u=floor(r/4) and v=floor(3r/4). -/
def openingCore {w : ℕ} (D : Rectangle w) (u g : ℕ) : Finset (Site w w) :=
  (D.expandAxes (u+g) u).sites

def openingWalls {w : ℕ} (D : Rectangle w) (u v g : ℕ) : Finset (Site w w) :=
  ((D.expandAxes u v).sites \ (D.expand u).sites) ∪
    ((D.expand v).sites \ (D.expandAxes (u+g) v).sites)

/-- Side ratio and both all-point bad-side tests (P2:L5982–5986).
On the second test the piece is fixed and the outer strips are unconditioned. -/
def VertexLaw.sideRatio (v : VertexLaw X) (Y U : v.Sites) (ω : v.Array) : ℝ :=
  v.conditionalDensity Y U ω / v.density Y ω

def VertexLaw.badSide (v : VertexLaw X) (Y U : v.Sites) (ω : v.Array) : Prop :=
  2 < v.sideRatio Y U ω ∨
    (1/32 : ℝ≥0∞) < v.law {ω' | v.sideRatio Y U (probPatch Y ω ω') < 1/2}

end
end SigmaModel.Gap
