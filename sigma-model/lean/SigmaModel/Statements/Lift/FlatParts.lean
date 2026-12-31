module

public import SigmaModel.Statements.Lift.Expansion

/-!
# Four pieces of the flat action (e.lift.flat, L3883–L3888 and L3892–L3900).
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel

noncomputable section

theorem LiftActionPart.sum_value {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (q : Config ((liftAux L D.strength).Grp 0) n) (V : Config ((liftAux L D.strength).Grp 1) n) :
    LiftActionPart.value D .kinetic q V + LiftActionPart.value D .cost q V +
      LiftActionPart.value D .poly q V + LiftActionPart.value D .remainder q V =
      D.chart.action q + D.chart.cost q V := by
  have h : D.chart.action q =
      LiftActionPart.value D .kinetic q V + LiftActionPart.value D .poly q V +
        LiftActionPart.value D .remainder q V := by
    simp only [LiftActionPart.value, spinActionFold, LiftStepData.chart, LiftStepData.localAction,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hc : LiftActionPart.value D .cost q V = D.chart.cost q V := rfl
  rw [h, hc]; ring

/-- e.lift.flat, L3883–L3888 and L3892–L3900, one term at a time.
The five-jet estimate is taken modulo functions of the output coordinates.
The graph and mean charts extend smoothly near the box, including its boundary.
Finite chart sums and the local smooth remainder justify the jets. -/
def LiftFlatPart (part : LiftActionPart) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ),
    (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly →
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∃ e₀ : ℕ,
    ∀ Cjet : ℕ → ℝ, ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.IsLocal φ A F σpoly Bpoly d Cjet →
    ∀ (E : Sph n),
      let X := liftAux L D.strength
      let s := Real.log D.strength
      ∃ U₂ : X.Grp 0 → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ,
      (∀ x, (U₂ x).totalDegree ≤ 4 ∧
        liftPolyNorm (D.polyWeight a (D.chart.parent x)) (U₂ x) ≤ C) ∧
      let Δ := fun p : D.CommonCoords =>
        let v := D.commonRead E p
        let ξ := D.chart.flatCoords E p.1 p.2
        part.value D v.1 v.2 - part.quadratic D p.1 ξ -
          D.strength⁻¹ * ∑ x, D.evalCommon (U₂ x) (p.1, ξ)
      let r := fun p => Δ p - Δ (p.1, 0)
      (∀ p ∈ D.commonBox 58, ContDiffAt ℝ 5 r p) ∧
        LiftJetLe 5 (D.commonBox 58) (K * D.strength⁻¹ ^ 2 * s ^ e₀) r

/-- e.lift.flat, L3883–L3888 and L3892–L3900.
`LiftChartReadout` and `SpinActionKernelSpec` give the finite quadratic and quartic terms. -/
def LiftFlatKinetic.Stmt : Prop := LiftFlatPart .kinetic
/-- e.lift.flat, L3883–L3888 and L3892–L3900.
Use `LiftChartReadout`, `BlockKernel`, and `Bg.SphereGraphChart` on the mean branch. -/
def LiftFlatCost.Stmt : Prop := LiftFlatPart .cost
/-- e.lift.flat, L3883–L3888 and L3892–L3900.
Use `LiftChartReadout` and the absolute exponential coefficient sums of `CoefBound`. -/
def LiftFlatPoly.Stmt : Prop := LiftFlatPart .poly
/-- e.lift.flat, L3883–L3888 and L3892–L3900.
The six jets of `LiftStepData.IsLocal` bound the remainder with zero quartic coefficient. -/
def LiftFlatRemainder.Stmt : Prop := LiftFlatPart .remainder


end
end SigmaModel
