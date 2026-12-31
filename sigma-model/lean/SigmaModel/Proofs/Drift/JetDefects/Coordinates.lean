module

public import SigmaModel.Proofs.Drift.JetDefects.Polynomial
public import SigmaModel.Proofs.Drift.JetDefects.Action
import SigmaModel.Proofs.Drift.MapFolding.TensorSlots
import SigmaModel.Proofs.Drift.MapFolding.SchurFold

/-!
# Coordinate readout of the tensor defects, L2238–2244 and L2424–2440

Each ordered slot is a site and tangent coordinate. A slot at the pinned
site has zero coordinate polynomial.
-/

public section

open Finset MvPolynomial

namespace SigmaModel.DriftJetDefects

noncomputable section

/-- The value of one tensor entry on the coordinate unit vectors. -/
@[expose] def slotEntry {d m : ℕ} {X : Type} (T : DriftTensor d X m)
    (I : Fin m → X × Fin d) : ℝ :=
  T (fun i => (I i).1) (fun i => EuclideanSpace.single (I i).2 1)

theorem tensor_diagonal_slots {X : Type} [Fintype X] {d m : ℕ}
    (T : DriftTensor d X m) (v : X → Amb d)
    (hT : ∀ I, ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, T I w = A w) :
    T.diag v = ∑ I : Fin m → X × Fin d, slotEntry T I * ∏ i, v (I i).1 (I i).2 := by
  classical
  rw [DriftMapFold.tensor_diag_eq_slot_sum T v hT]
  let e : ((Fin m → X) × (Fin m → Fin d)) ≃ (Fin m → X × Fin d) :=
    ⟨fun a i => (a.1 i, a.2 i), fun a => (fun i => (a i).1, fun i => (a i).2),
      fun _ => rfl, fun _ => rfl⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

theorem derivative_multilinear {X : Type} [Fintype X] [DecidableEq X] {d m : ℕ}
    (f : (X → Amb d) → ℝ) (I : Fin m → X) :
    ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, driftDerivative f I w = A w := by
  refine ⟨(iteratedFDeriv ℝ m f 0).compContinuousLinearMap
    (fun i => ContinuousLinearMap.single ℝ (fun _ : X => Amb d) (I i)), fun w => ?_⟩
  simp only [driftDerivative, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.single_apply]

theorem map_entry_multilinear {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {d m : ℕ} (Q : Matrix Y X ℝ) (T : DriftTensors d X)
    (t : ℝ) (I : Fin m → Y) :
    ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, driftFiniteMap Q T t m I w = A w := by
  unfold driftFiniteMap
  exact derivative_multilinear _ I

/-- The pin is substituted by the zero polynomial. -/
def pinnedCoordinate {s d : ℕ} [NeZero s] (i : Site s s × Fin d) :
    MvPolynomial (DriftFinitePin s d) ℝ :=
  if h : i.1 = 0 then 0 else X (⟨i.1, h⟩, i.2)

theorem pinnedCoordinate_eval {s d : ℕ} [NeZero s] (i : Site s s × Fin d)
    (z : DriftFinitePin s d → ℝ) :
    (pinnedCoordinate i).eval z = driftFiniteUnpin z i.1 i.2 := by
  unfold pinnedCoordinate driftFiniteUnpin
  split <;> simp_all

theorem pinnedCoordinate_degree {s d : ℕ} [NeZero s] (i : Site s s × Fin d) :
    (pinnedCoordinate i).totalDegree ≤ 1 := by
  unfold pinnedCoordinate
  split <;> simp

theorem pinnedCoordinate_norm {s d : ℕ} [NeZero s] (i : Site s s × Fin d) :
    driftPolynomialNorm (pinnedCoordinate i) ≤ 1 := by
  unfold pinnedCoordinate
  split <;> simp [polynomial_norm_X_le, polynomial_norm_zero]

theorem tensorNorm_entry {X : Type} {d m : ℕ} (dist : X → X → ℝ)
    (T : DriftTensor d X m) {B : ℝ} (hB : 0 ≤ B)
    (hT : driftTensorNorm dist 0 T ≤ ENNReal.ofReal B)
    (I : Fin m → X × Fin d) : |slotEntry T I| ≤ B := by
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  apply le_trans _ hT
  unfold driftTensorNorm slotEntry
  apply le_iSup_of_le (fun i => (I i).1)
  apply le_iSup_of_le (fun i => EuclideanSpace.single (I i).2 1)
  apply le_iSup_of_le (fun i => by simp)
  simp

end

end SigmaModel.DriftJetDefects
