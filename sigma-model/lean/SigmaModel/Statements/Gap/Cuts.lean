module

public import SigmaModel.Defs.Gap.Rectangles

/-!
# u.gap.cut-density, l.gap.cut
P2:L5843–5896. Corner and box factors are separated, with both prescriptions
contained in the conditioning set in the entropy comparison.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Gap

/-- Factorization for disjoint boxes and a corner region. P2:L5853–5858.
The interaction sum version includes zero straight pieces. -/
def GapCutDensity.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    ∀ (m : ℕ) (B Y U₀ : Fin m → v.Sites) (V : v.Sites),
      (∀ i, Y i ⊆ B i ∧ Disjoint V (B i)) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      let U := Finset.univ \ (V ∪ Finset.univ.biUnion B)
      (∀ i, U₀ i ⊆ U) →
      ∀ q : v.Array,
      |Real.log (v.conditionalDensity (V ∪ Finset.univ.biUnion Y) U q /
        (v.density V q * ∏ i, v.conditionalDensity (Y i) (U₀ i) q))| ≤
        interaction C c V (Finset.univ \ V) +
          ∑ i, interaction C c (B i) (Finset.univ \ (B i ∪ U₀ i))

/-- Short ends and long sides of the box have different costs. P2:L5851–5853.
The normal interval including both outer strips must embed in the circle. -/
def GapPieceInteraction.Stmt : Prop :=
  ∀ C c : ℝ, 0 < C → 0 < c → ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧
    ∀ w : ℕ, 3 ≤ w → ∀ [NeZero w], ∀ (D : Rectangle w) (axis : Bool) (k : ℕ),
      D.valid → 1 ≤ k → D.axisLength axis ≤ k →
      D.axisLength axis + 4*k ≤ w →
      interaction C c (D.normalBox axis k).sites
        (Finset.univ \ ((D.normalBox axis k).sites ∪ D.outerStrips axis k)) ≤
      C' * (k + (D.axisLength (!axis) : ℝ)*Real.exp (-c'*k))

/-- Four free rectangles with a common cut depth. P2:L5845, L5861–5896.
The two prescribed laws can use different prescription sets. -/
def GapCutEntropy.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected →
    ∀ b : ℕ, 1 ≤ b → ∀ ε > (0 : ℝ), ∃ g₀ : ℕ,
      ∀ j g, g₀ ≤ g → b ≤ g →
      let v := F j
      ∀ (D : Fin 4 → Rectangle v.w) (axis : Fin 4 → Bool),
        cutGeometry D axis g →
        ∀ P P' : v.Sites, (∀ i, Disjoint (P ∪ P') (D i).sites) →
        ∀ q q' : v.Array, ∃ k : ℕ, g ≤ k ∧ k+b ≤ 2*g ∧
          entropy (marginal (v.given P q) (cutSet D axis k b))
            (marginal (v.given P' q') (cutSet D axis k b)) ≤ ENNReal.ofReal (ε*g)

/-- Two free rings at the prescribed inner and outer ranges. P2:L5847, L5861–5896.
The radius threshold is after the fixed width and aspect bound. -/
def GapRingEntropy.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected →
    ∀ b : ℕ, 1 ≤ b → ∀ A : ℝ, 1 ≤ A → ∀ ε > (0 : ℝ), ∃ r₀ : ℕ,
      ∀ j r, r₀ ≤ r → 1 ≤ r →
      let v := F j
      ∀ D : Rectangle v.w, D.valid → D.longest+4*r ≤ v.w →
        (D.longest : ℝ) ≤ A*r →
        ∀ P P' : v.Sites, Disjoint (P ∪ P') ((D.expand r).sites \ D.sites) →
        ∀ q q' : v.Array, ∃ s t : ℕ,
          1 ≤ s ∧ r ≤ 8*s ∧ 6*s ≤ r ∧ 5*r ≤ 6*t ∧ 8*t ≤ 7*r ∧ t+b ≤ r ∧
          s+b ≤ t ∧
          entropy (marginal (v.given P q) (D.ring s b ∪ D.ring t b))
            (marginal (v.given P' q') (D.ring s b ∪ D.ring t b)) ≤
              ENNReal.ofReal (ε*r)

end SigmaModel
