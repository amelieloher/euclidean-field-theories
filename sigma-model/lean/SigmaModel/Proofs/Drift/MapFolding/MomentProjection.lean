module

public import SigmaModel.Proofs.Drift.MapFolding.VertexProjection
public import SigmaModel.Proofs.Drift.MapFolding.SlotPair

/-!
# Projection commutes with the differentiated Gaussian expectation

L2262 and L2435. The coefficient can be summed over the lifts after
differentiation, because a fixed quotient has finitely many slot tuples.
-/

public section

open Finset MeasureTheory
open SigmaModel.Bg

namespace SigmaModel.DriftMapFold

open Classical in
theorem projected_moment_jet {d n m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (P : Periods X) (Q : Periods Y)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (hb : Summable fun J => |b J|)
    (K : X → Y → ℝ) (S : Matrix (X × Fin d) (X × Fin d) ℝ)
    (hS : S.PosSemidef) (fallback : X × Fin d)
    (I : Fin m → Y) (w : Fin m → Amb d) :
    let μ := gaussianCoords 0 S
    let U := ActionMonomial.gaussianField (d := d) K
    let V (J : Fin n → (X ⊕ Y) × Fin d) : ActionMonomial d X Y := ⟨n, J, 1⟩
    let D (J : Fin n → (X ⊕ Y) × Fin d) :=
      driftDerivative (fun v => ∫ z, (V J).eval (U z v) v ∂μ) I w
    (∑ x, driftDerivative
      (fun v => ∫ z, (projectedVertex g P Q b x).eval (U z v) v ∂μ) I w) =
      ∑ a : Y, ∑' J, b J * D (projectedSlot g P Q a ∘ J) := by
  classical
  intro μ U V D
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_projected_coefficients (fun J => projectedSlot g P Q a ∘ J) b hb D]
  refine sum_congr rfl fun J _ => ?_
  let c := projectedCoefficient g P Q b a J
  have he (v : Y → Amb d) :
      (∫ z, (projectedVertex g P Q b (a, J)).eval (U z v) v ∂μ) =
        c • ∫ z, (V J).eval (U z v) v ∂μ := by
    simp only [projectedVertex, ActionMonomial.eval, V, one_mul, smul_eq_mul, integral_const_mul]
    rfl
  rw [funext he]
  unfold driftDerivative
  rw [iteratedFDeriv_const_smul_apply' (a := c) (ActionMonomial.gaussian_mean_slot_smooth
    (V J) K fallback S hS m).contDiffAt]
  rfl

open Classical in
theorem projected_pair_jet {d n l m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (P : Periods X) (Q : Periods Y)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (b' : (Fin l → DriftVertexSlot d) → ℝ)
    (hb : Summable fun J => |b J|) (hb' : Summable fun J => |b' J|)
    (K : X → Y → ℝ) (S : Matrix (X × Fin d) (X × Fin d) ℝ)
    (hS : S.PosSemidef) (fallback : X × Fin d)
    (I : Fin m → Y) (w : Fin m → Amb d) :
    let V (J : Fin n → (X ⊕ Y) × Fin d) : ActionMonomial d X Y := ⟨n, J, 1⟩
    let V' (J : Fin l → (X ⊕ Y) × Fin d) : ActionMonomial d X Y := ⟨l, J, 1⟩
    let D (J : Fin n → (X ⊕ Y) × Fin d) (J' : Fin l → (X ⊕ Y) × Fin d) :=
      driftDerivative ((V J).gaussianPairCovariance (V' J') K S) I w
    (∑ x, ∑ y, driftDerivative
      ((projectedVertex g P Q b x).gaussianPairCovariance (projectedVertex g P Q b' y) K S)
      I w) =
      ∑ a : Y, ∑ a' : Y, ∑' J, ∑' J', (b J * b' J') *
        D (projectedSlot g P Q a ∘ J) (projectedSlot g P Q a' ∘ J') := by
  classical
  intro V V' D
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a' _ => ?_
  rw [← sum_projected_coefficient_pairs (fun J => projectedSlot g P Q a ∘ J)
    (fun J => projectedSlot g P Q a' ∘ J) b b' hb hb' D]
  refine sum_congr rfl fun J _ => sum_congr rfl fun J' _ => ?_
  let c := projectedCoefficient g P Q b a J
  let c' := projectedCoefficient g P Q b' a' J'
  let A := projectedVertex g P Q b (a, J)
  let B := projectedVertex g P Q b' (a', J')
  have he (v : Y → Amb d) :
      A.gaussianPairCovariance B K S v =
        (c * c') • (V J).gaussianPairCovariance (V' J') K S v := by
    rw [ActionMonomial.gaussianPairCovariance_eq_masked A B K S fallback,
      ActionMonomial.gaussianPairCovariance_eq_masked (V J) (V' J') K S fallback]
    simp only [smul_eq_mul, V, V', one_mul]
    congr 1
  change driftDerivative (A.gaussianPairCovariance B K S) I w = _
  rw [funext he]
  unfold driftDerivative
  rw [iteratedFDeriv_const_smul_apply' (a := c * c')
    (ActionMonomial.gaussianPairCovariance_smooth (V J) (V' J') K S hS fallback m).contDiffAt]
  rfl

end SigmaModel.DriftMapFold

