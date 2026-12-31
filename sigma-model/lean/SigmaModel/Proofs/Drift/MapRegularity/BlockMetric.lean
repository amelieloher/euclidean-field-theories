module

public import SigmaModel.Defs.Step.Prefix
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Fine and coarse distances for `DriftMapRegularity`

L2338–2343. For fixed offsets, the coarse distance is at most the fine
distance plus the separation of the offsets, divided by the side.
This works for every compatible pair of periods.
-/

public section

open scoped Matrix
open SigmaModel.ObsTorus

namespace SigmaModel.DriftMapRegularity

theorem block_distance_le {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (x y : Y) (k l : Lattice) :
    (g.side : ℝ) * Q.dist x y ≤
      P.dist (P.siteOf g Q x k) (P.siteOf g Q y l) + euclNorm (l - k) := by
  let a := Q.lift y - Q.lift x
  let b := l - k
  let w := g.mat *ᵥ a + b
  have hw : P.proj w = P.siteOf g Q y l - P.siteOf g Q x k := by
    simp only [w, a, b, Periods.siteOf, Matrix.mulVec_sub, map_add, map_sub]
    abel
  obtain ⟨z, hz, hnorm⟩ := exists_shortest P (P.siteOf g Q x k) (P.siteOf g Q y l)
  have hzero : P.proj (z - w) = 0 := by rw [map_sub, hz, hw, sub_self]
  obtain ⟨t, ht, hzt⟩ := (hPQ (z - w)).mp hzero
  have ht' : Q.proj (a + t) = y - x := by simp [a, ht, Q.proj_lift]
  have hrepr : g.mat *ᵥ (a + t) = z - b := by
    rw [Matrix.mulVec_add, ← hzt]
    dsimp only [w]
    abel
  calc
    _ ≤ (g.side : ℝ) * euclNorm (a + t) :=
      mul_le_mul_of_nonneg_left (dist_le Q ht') (Nat.cast_nonneg _)
    _ = euclNorm (z - b) := by rw [← hg.euclNorm_mat, hrepr]
    _ = euclNorm (z + -b) := by rw [sub_eq_add_neg]
    _ ≤ euclNorm z + euclNorm (-b) := euclNorm_add_le _ _
    _ = _ := by rw [hnorm, euclNorm_neg]

end SigmaModel.DriftMapRegularity
