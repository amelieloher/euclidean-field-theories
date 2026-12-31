module

public import SigmaModel.Defs.Exp.Opened
public import SigmaModel.Statements.Exp.Main

/-!
# Locality of the integrals (paper, L1471-L1487, proof L1500-L1507)

The parts of `SelectionsLocal` (p.exp.product/local), which follows from them by induction over the
components. The weight of a selection is computed in the union of its supports. `RegionFree` says
that a larger region gives the same value: this is what "removing other components preserves means
and marginal covariances" means here. The statements hold on every torus with sides `≥ C_L M'` and
on the plane.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

open Bg.Polymer

open Classical in
/-- **Supports, anchors and tests** (L1471-L1477, L1485-L1486, proof L1500-L1505): supports are
nonempty and consist of ends of internal bonds, anchors are probability weights in the support, and
the tests separate over components. Every active bond meets the old label which assigns it, and two
labels which exclude each other intersect. No largeness is needed. -/
def SelectionTests.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G G' : Type) [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G'),
    (∀ l, (X.supp l).Nonempty) ∧ (∀ l, X.T'.sites (X.T'.bondsIn (X.supp l)) = X.supp l) ∧
      (∀ l, l.outs ⊆ X.T'.bondsIn (X.supp l)) ∧
      (∀ l o, X.anchor l o ≠ 0 → o ∈ X.supp l) ∧ (∀ l o, 0 ≤ X.anchor l o) ∧
      (∀ l, ∑ o ∈ X.supp l, X.anchor l o = 1) ∧
      ∀ D, X.ValidSel D ↔ ∀ C ∈ components X.supp D, X.ValidSel C

/-- Regional marginals (p.exp.product/local, L1471, L1501–L1507).
All fixed and drawn sites attached to the marks are inside the support. The smaller region gives
the same mean and covariance at sites whose window buffer stays inside. Uses `WindowLocal`
and the support and path bounds used in `PrecisionAt`. -/
def RegionMarginals.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun _ _ _ _ _ X => ∀ B C,
      let S := supportUnion X.supp C
      let μ := StepOn.patternOf C
      X.ValidSel C → S ⊆ B →
        X.fixed B μ = X.fixed S μ ∧ X.drawn B μ = X.drawn S μ ∧
        ∀ U, wide X.g X.T' X.M 1 U ⊆ S →
          (∀ x ∈ X.sites U, (x ∈ X.free B μ ↔ x ∈ X.free S μ) ∧
            ∀ V q, X.mu ⟨B, μ, V, q⟩ x = X.mu ⟨S, μ, V, q⟩ x) ∧
          ∀ x ∈ X.sites U, ∀ y ∈ X.sites U, X.covK B μ x y = X.covK S μ x y

/-- **The region does not matter** (L1505-L1506): if the region `B` contains the support of a
selection, the integral is the same as in the support itself. All tests, matrices and paths of a
factor stay within `20M`, those of the compulsory factor within `18M` of the marks, and the
covariance of the free spins used does not change. Both integrals use the same `GoodOutput` guard.
Uses `RegionMarginals` and `Bg.GaussianAffineImage`. -/
def RegionFree.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ _ _ _ _ X =>
      ∀ (C : Finset (StepLabel G G')) (B : Finset G')
      (V : Config G' n), X.ValidSel C → supportUnion X.supp C ⊆ B →
        X.weightIn B C V = X.weightIn (supportUnion X.supp C) C V

/-- **The integrals of far selections separate** (L1484-L1487, L1505-L1507): two admissible
selections with disjoint supports, for an output which passes the tests of both. Fixed spins, draws
and Gaussian variables of the two are independent. Without the tests the factor of a component
without output marks would depend on the marks of the other (`hasOutput`). Uses `WindowLocal`. -/
def WeightSplit.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ _ _ _ _ X => ∀ (C C' : Finset (StepLabel G G'))
      (V : Config G' n), X.ValidSel C → X.ValidSel C' →
        Disjoint (supportUnion X.supp C) (supportUnion X.supp C') →
        X.selections.test X.T' X.u' V C → X.selections.test X.T' X.u' V C' → by
          classical exact X.selections.weight (C ∪ C') V =
            X.selections.weight C V * X.selections.weight C' V

/-- Component-product identity (p.exp.product/local, L1484–L1487, L1501–L1507).
Reduce to `WeightSplit` by induction over the disjoint connected components. The
test on each subfamily follows from the test on the union and `SelectionTests`. -/
def WeightComponents.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun _ _ _ _ _ X => ∀ V D, X.ValidSel D →
      X.selections.test X.T' X.u' V D →
        X.selections.weight D V = ∏ C ∈ components X.supp D, X.selections.weight C V

/-- **The integral uses the output in its support** (L1471-L1473): the masks at the bonds in use
test the region only, because `R_* log(2/u) ≤ c M`. The `GoodOutput` guard uses the same
internal bonds. -/
def WeightLocal.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun _ _ _ _ _ X => ∀ C, X.ValidSel C →
      DependsOn (X.selections.weight C) (supportUnion X.supp C : Set _)

/-- **Measurability and spin invariance** (L1749-L1750). The integrand is jointly measurable in the
output, the fixed spins and the Gaussian variables: it is a finite combination of indicators,
continuous functions, limits of series, the measurable old weights, and the old smooth errors, which
are continuous on the extension by `AmbientSmooth` and occur with their masks only. Both laws are
invariant under a common orthogonal map of the spins. For the empty selection the weight is one. -/
def WeightInvariant.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ _ _ _ _ X => ∀ C : Finset (StepLabel G G'),
      Measurable (X.selections.weight C) ∧
        (∀ (h : Amb n ≃ₗᵢ[ℝ] Amb n) V, X.selections.weight C (rotConfig h V) =
          X.selections.weight C V) ∧
        ∀ V, X.selections.weight ∅ V = 1

/-- **The integrals converge** (L1481-L1486): for an admissible selection, a region which contains
its support, and an output with chords below `4u'` at the unmarked bonds of the support, the
integrand is measurable and bounded. The spins are unit vectors, the first cutoffs keep `T · q` away
from zero, the second cutoffs keep the free spins near their parents, so that the series converge,
and the old families are bounded on their masks. The restricted domains of
`RestrictedWindowDomain` and `RestrictedMatrixWalkDomain` give the absolute walk envelopes. -/
def IntegrandBounded.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ _ _ _ _ X =>
      ∀ (C : Finset (StepLabel G G')) (B : Finset G')
      (V : Config G' n) (A : G' → Option Lattice), X.ValidSel C → supportUnion X.supp C ⊆ B →
        X.GoodOutput C V →
          Measurable (fun p : Config (X.fixed B (StepOn.patternOf C)) n ×
              (X.free B (StepOn.patternOf C) × Fin n → ℝ) =>
            X.integrand B C V A (X.sample B (StepOn.patternOf C) V p.1 p.2)) ∧
          ∃ K, ∀ q, ‖X.integrand B C V A q‖ ≤ K

end SigmaModel


