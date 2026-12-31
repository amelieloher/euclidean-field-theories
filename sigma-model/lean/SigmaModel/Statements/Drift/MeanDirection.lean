module

public import SigmaModel.Defs.Drift.Tensors
public import SigmaModel.Statements.Bg.Gauss.SphereChart

/-!
# u.s67.mean-direction, L2503–2511

The gauge uses the Euclidean space of free coordinates to parametrize the
mean-zero plane. Its constant Jacobian is absorbed in the area normalization.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

noncomputable section

/-- The pin is set to zero before subtracting the unweighted mean. -/
def driftMeanGauge {d s : ℕ} [NeZero s]
    (z : ({x : Site s s // x ≠ 0} × Fin d) → ℝ) (x : Site s s) : Amb d :=
  let a := fun (y : Site s s) (i : Fin d) =>
    if hy : y ≠ 0 then z (⟨y, hy⟩, i) else 0
  WithLp.toLp 2 fun i => a x i - ((s : ℝ) ^ 2)⁻¹ * ∑ y, a y i

/-- The product of area factors and the Jacobian in L2505, evaluated inside
the common chart. -/
def driftMeanChartWeight {d s : ℕ} [NeZero s] (u : Site s s → Amb d) : ℝ :=
  (∏ x, (Real.sqrt (1 - ‖u x‖ ^ 2))⁻¹) *
    (((s : ℝ) ^ 2)⁻¹ * ∑ x, Real.sqrt (1 - ‖u x‖ ^ 2)) ^ d

/-- u.s67.mean-direction, L2503–2511. `f` is a bounded measurable invariant
test of the ambient spins, supported on configurations in the positive
hemisphere about their mean. The cutoff used for the Laplace calculation
selects such tests. This change of measure includes integrability of the
right-hand side. -/
def DriftMeanDirection.Stmt : Prop :=
  ∀ (d s : ℕ) [NeZero s], 1 ≤ d → 3 ≤ s →
    ∃ c : ℝ, 0 < c ∧ ∀ f : (Site s s → Amb (d + 1)) → ℝ,
      Measurable f → (∃ B : ℝ, ∀ q, |f q| ≤ B) →
      (∀ (g : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1))
        (q : Config (Site s s) (d + 1)),
        f (fun x => g (q x : Amb (d + 1))) = f (fun x => (q x : Amb (d + 1)))) →
      (∀ q : Config (Site s s) (d + 1),
        (∃ x, inner ℝ (∑ y, (q y : Amb (d + 1))) (q x : Amb (d + 1)) ≤ 0) →
        f (fun x => (q x : Amb (d + 1))) = 0) →
      let v := fun z : ({x : Site s s // x ≠ 0} × Fin d) → ℝ => driftMeanGauge z
      let g := fun z =>
        if ∀ x, ‖v z x‖ < 1 then
          f (fun x => driftChart (v z x)) * driftMeanChartWeight (v z)
        else 0
      Integrable g ∧
      (∫ q, f (fun x => (q x : Amb (d + 1))) ∂productUnif (Site s s) (d + 1)) =
        c * ∫ z, g z

end

end SigmaModel
