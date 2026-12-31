module

public import SigmaModel.Statements.Prob.Adaptive
public import SigmaModel.Statements.Entropy.Relative
public import SigmaModel.Defs.Spins

/-!
# u.tilt.rectangle (P2:L5314–5324,L5342–5351)
Pointwise normalized conditional densities with a fixed assignment outside
each rectangle. A conditional product comparison is expressed by domination
of measures. This is equivalent to the displayed two-sided log ratios.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- The product argument uses a finite family of disjoint rectangles (the
estimate below holds for any disjoint sets). The geometric perimeter and
separation estimates bound the displayed pair sums in the application. -/
def TiltRectangleProduct.Stmt : Prop :=
  open Classical in
  ∀ (R : ℕ), 3 ≤ R → ∀ [NeZero R],
    ∀ (X I : Type) [MeasurableSpace X] [Fintype I] [DecidableEq I]
      (base : Measure X) [IsProbabilityMeasure base]
      (U : (Site R R → X) → ℝ) (C c M : ℝ),
      0 < C → 0 < c → Measurable U → (∀ q, |U q| ≤ M) →
      (∀ q x y v w, x ≠ y →
        |U (Function.update (Function.update q x v) y w) -
          U (Function.update q x v) - U (Function.update q y w) + U q| ≤
            C * Real.exp (-c*siteDist x y)) →
      ∀ E : I → Finset (Site R R),
        (∀ i j, i ≠ j → Disjoint (E i) (E j)) →
      ∀ w fixed : Site R R → X,
        let W := Finset.univ \ Finset.univ.biUnion E
        let weight := fun q => ENNReal.ofReal (Real.exp (-U q))
        let μ := normalize ((Measure.pi fun _ : Site R R => base).withDensity weight)
        let cond := probPrescribedLaw (fun _ : Site R R => base) weight W w
        let π := fun i => (probPrescribedLaw (fun _ : Site R R => base) weight
          (Finset.univ \ E i) (probPatch W w fixed)).map (fun (q : Site R R → X) (x : E i) => q x)
        let joint := cond.map (fun q i (x : E i) => q x)
        let cost := fun i (A : Finset (Site R R)) =>
          C * ∑ y ∈ E i, ∑ z ∈ A, Real.exp (-c*siteDist y z)
        let err := ∑ i, cost i ((Finset.univ.biUnion E) \ E i)
        (∀ i, IsProbabilityMeasure (π i) ∧
          π i ≤ ENNReal.ofReal (Real.exp (cost i (Finset.univ \ E i))) •
            μ.map (fun (q : Site R R → X) (x : E i) => q x) ∧
          μ.map (fun (q : Site R R → X) (x : E i) => q x) ≤
            ENNReal.ofReal (Real.exp (cost i (Finset.univ \ E i))) • π i) ∧
        joint ≤ ENNReal.ofReal (Real.exp err) • Measure.pi π ∧
        Measure.pi π ≤ ENNReal.ofReal (Real.exp err) • joint

end SigmaModel

