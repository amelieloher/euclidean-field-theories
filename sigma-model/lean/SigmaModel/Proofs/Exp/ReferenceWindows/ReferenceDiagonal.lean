module

public import SigmaModel.Proofs.Exp.ReferenceWindows.Geometry
public import SigmaModel.Proofs.Exp.ReferenceWindows.Precision
public import SigmaModel.Proofs.Exp.ReferenceWindows.WindowTransport

/-!
# Reference diagonals for FreeReferenceWindows and VolumeBookkeeping
The full plane windows in L1427 depend only on the position in the block.
-/

public section

open scoped Matrix

namespace SigmaModel.ExpReferenceWindows

theorem mem_reference_window (x z : Lattice) {r : ℝ} (hr : 0 ≤ r) :
    z ∈ window Periods.plane.dist (planeBall x (3 * r + 3)) r x ↔
      euclNorm (z - x) ≤ r := by
  classical
  rw [window, Finset.mem_filter, mem_planeBall, plane_dist, ← neg_sub z x,
    ObsTorus.euclNorm_neg]
  exact ⟨And.right, fun h => ⟨h.trans (by linarith), h⟩⟩

/-- The window diagonal is invariant under translation by the grid. -/
theorem nuFree_translate (X : StepData) (n : ℕ) {ε : EdgeCoef}
    (hroot : X.O.root = edgeKer ε) (ha : X.O.avg = X.g.avg) (Y x : Lattice) :
    X.nuFree n (x + X.g.mat *ᵥ Y) = X.nuFree n x := by
  classical
  let r : ℝ := X.range
  have hr : 0 ≤ r := Nat.cast_nonneg _
  let a := X.g.mat *ᵥ Y
  let S := window Periods.plane.dist (planeBall x (3 * r + 3)) r x
  let T := window Periods.plane.dist (planeBall (x + a) (3 * r + 3)) r (x + a)
  have hx : x ∈ S :=
    (mem_reference_window x x hr).mpr (by simpa [euclNorm] using hr)
  have hy : x + a ∈ T :=
    (mem_reference_window (x + a) (x + a) hr).mpr (by simpa [euclNorm] using hr)
  let f : S ≃ T :=
    { toFun := fun z => ⟨z.val + a,
        (mem_reference_window (x + a) _ hr).mpr (by
          simpa using (mem_reference_window x z.val hr).mp z.property)⟩
      invFun := fun z => ⟨z.val - a, (mem_reference_window x _ hr).mpr (by
        rw [show z.val - a - x = z.val - (x + a) by abel]
        exact (mem_reference_window (x + a) _ hr).mp z.property)⟩
      left_inv z := Subtype.ext (add_sub_cancel_right _ _)
      right_inv z := Subtype.ext (sub_add_cancel _ _) }
  unfold StepData.nuFree
  rw [plane_gram]
  congr 1
  symm
  refine windowLog_eq_of_equiv hx hy f (Subtype.ext rfl) fun i j => ?_
  exact (cut_gram_translate hroot ha Y i.val j.val).symm

end SigmaModel.ExpReferenceWindows
