module

public import SigmaModel.Defs.FormCalc.RotLabels
public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Defs.Lift.Rotations

/-!
# l.cost.labels (L4799–L4809, L4814–L4916)

The norm of the one-label test is the norm for the exterior graph at speed r/√β.
The two-label test uses the joint energy `FormCalc.hodgeEnergy`. This includes the
exterior derivative tests arising from `FormCalc.SlowTests.Stmt` (L4940).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix

namespace SigmaModel

open FormCalc

/-- The norm on the one-label tests, in the direct integral of the exterior graphs.
The graph membership and measurable representatives are supplied in the estimate. -/
noncomputable def costOneTestNorm {R n : ℕ} [NeZero R] (β : ℝ) (Q : Finset (Site R R))
    (V : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
    (D : Config (Site R R) n → Idx (Site R R) n 2 → ℝ) : ℝ≥0∞ :=
  (∫⁻ η, ENNReal.ofReal
    (‖boxCls β Q V η‖ ^ 2 + ‖boxCls β Q D η‖ ^ 2) ∂torusLaw β R R n) ^ (1 / 2 : ℝ)

/-- The duality pairing with an exterior weight, evaluated after the microscopic restriction. -/
noncomputable def costBoxPairing {R n k : ℕ} [NeZero R] (β : ℝ) (Q : Finset (Site R R))
    (v : Config (Site R R) n → ℝ)
    (U V : Config (Site R R) n → Idx (Site R R) n k → ℝ) : ℝ :=
  ∫ η, Real.sqrt (v η) * ⟪boxCls β Q V η, boxCls β Q U η⟫_ℝ ∂torusLaw β R R n

/-- Microscopic field after applying a matrix between rotation labels. -/
noncomputable def costOneAction {R n : ℕ} [NeZero R] {Λ : Type*} [Fintype Λ]
    (J : Matrix (LiftLabel (Site R R) n) Λ ℝ) (F : Λ → ℝ)
    (q : Config (Site R R) n) : Idx (Site R R) n 1 → ℝ :=
  oneArr fun x j => liftGenerator (J *ᵥ F) x (q x) j

open Classical in
/-- Microscopic two-form after acting on both labels. Use the shared ordered-pair convention. -/
noncomputable def costTwoAction {R n : ℕ} [NeZero R] {Λ : Type*} [Fintype Λ]
    (J : Matrix (LiftLabel (Site R R) n) Λ ℝ) (F : Matrix Λ Λ ℝ)
    (q : Config (Site R R) n) : Idx (Site R R) n 2 → ℝ :=
  rotWedge (fun α xi => liftGenerator (J *ᵥ Pi.single α 1) xi.1 (q xi.1) xi.2) F

end SigmaModel

