module

public import SigmaModel.Defs.Gap.Vertex

/-!
# u.gap.single, u.gap.direct, b.gap-density
P2:L5778–5785. All prescriptions use the actual positive finite-product density.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel

open Gap

/-- One-site oscillation implies bounded, positive integrals and bounded conditional
density, including the empty marginal. P2:L5778. -/
def GapConditionalDensity.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    (∀ S, Measurable (v.mass S) ∧ ∀ q, 0 < v.mass S q) ∧
    IsProbabilityMeasure v.law ∧
    ∀ S P : v.Sites, Disjoint S P →
      Measurable (v.conditionalDensity S P) ∧ ∀ q : v.Array,
      IsProbabilityMeasure (v.given P q) ∧
      (∀ z, |Real.log (v.conditionalDensity S P z)| ≤ C*S.card) ∧
      (∀ z, 0 < v.conditionalDensity S P z) ∧
      marginal (v.given P q) S =
        (Measure.pi fun _ : S => v.base).withDensity (fun z =>
          ENNReal.ofReal (v.conditionalDensity S P
            (fun x => if h : x ∈ S then z ⟨x,h⟩ else q x)))

/-- Mixed energy increments bound the change of conditional log density on any
projection S of the free set A, when only T changes among the prescriptions.
P2:L5780–5785. -/
def GapDirectInfluence.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    ∀ A T S : v.Sites, Disjoint A T → S ⊆ A →
      ∀ q q' : v.Array, (∀ x ∉ T, q x = q' x) →
        |Real.log (v.conditionalDensity S (Finset.univ \ A) q /
          v.conditionalDensity S (Finset.univ \ A) q')| ≤ interaction C c A T

/-- Boundary charging of the exponential pair sum. P2:L5782–5783.
Pairwise separation handles empty sets without a minimum over an empty carrier. -/
def GapBoundarySum.Stmt : Prop :=
  ∀ C c : ℝ, 0 < C → 0 < c → ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧
    ∀ w : ℕ, 3 ≤ w → ∀ [NeZero w], ∀ S T : Finset (Site w w),
      Disjoint S T → ∀ t : ℕ, (∀ x ∈ S, ∀ y ∈ T, t ≤ siteDist x y) →
      interaction C c S T ≤ C' * (boundary S).card * Real.exp (-c'*t)

end SigmaModel
