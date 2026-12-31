module

public import SigmaModel.Proofs.Pred.Distance.AxisGeometry
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! Plane and finite distances of cut-grid parents, P2:L2440 and P2:L3230. -/

public section

namespace SigmaModel.Pred.Distance

open Compact CompactGridFacts Bg

theorem liftIndex_bounds (g : Grid) (hg : g.Legal) (x y : Lattice) :
    (g.L : ℝ) * ((stepNorm (g.liftIndex x-g.liftIndex y) : ℝ) - 2) ≤ stepNorm (x-y) ∧
      (stepNorm (x-y) : ℝ) ≤ (g.L + 1 : ℝ) * (stepNorm (g.liftIndex x-g.liftIndex y) + 2) := by
  have h₀ := liftAxis_bounds g hg (x 0) (y 0)
  have h₁ := liftAxis_bounds g hg (x 1) (y 1)
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Grid.liftIndex]
  constructor
  · exact_mod_cast (show (g.L : ℤ) *
        (|g.liftAxis (x 0) - g.liftAxis (y 0)| + |g.liftAxis (x 1) - g.liftAxis (y 1)| - 2) ≤
          |x 0 - y 0| + |x 1 - y 1| by linarith [h₀.1, h₁.1])
  · exact_mod_cast (show |x 0-y 0| + |x 1-y 1| ≤ ((g.L : ℤ)+1) *
        (|g.liftAxis (x 0)-g.liftAxis (y 0)| + |g.liftAxis (x 1)-g.liftAxis (y 1)| + 2) by
        linarith [h₀.2,h₁.2])

private theorem liftAxis_proj (g : Grid) (x : ℤ) :
    (g.liftAxis x : ZMod g.coarse) =
      (axisIndex g.L g.remainder (x : ZMod g.fine).val : ZMod g.coarse) := by
  have hR : (0 : ℤ) < g.fine := by exact_mod_cast NeZero.pos g.fine
  have hr : ((x % (g.fine : ℤ)).toNat : ℤ) = x % (g.fine : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hR.ne')
  have hv := ZMod.val_intCast (n := g.fine) x
  have he : (x % (g.fine : ℤ)).toNat = (x : ZMod g.fine).val := by omega
  simp [Grid.liftAxis, he]

theorem liftIndex_proj (g : Grid) (x : Lattice) :
    (Periods.square g.coarse g.coarse).proj (g.liftIndex x) =
      g.index ((Periods.square g.fine g.fine).proj x) :=
  Prod.ext (liftAxis_proj g (x 0)) (liftAxis_proj g (x 1))

theorem finite_index_dist (g : Grid) (hg : g.Legal) (x y : g.X) :
    (g.L : ℝ) * ((siteDist (g.index x) (g.index y) : ℝ) - 2) ≤ siteDist x y := by
  let T := Periods.square g.fine g.fine
  let u := T.lift x
  let d := centeredSite (y-x)
  let v := u + d
  have hu : T.proj u = x := T.proj_lift _
  have hd : T.proj d = y - x := Bg.PathGeometry.reduce_centered _
  have hv : T.proj v = y := by rw [map_add, hu, hd]; abel
  have hn : stepNorm (u-v) = siteDist x y := by
    rw [show u-v = -d by dsimp [v]; abel, ObsLoads.stepNorm_neg,
      Bg.PathGeometry.dist_centered]
    rfl
  have hip := liftIndex_proj g u
  have hjp := liftIndex_proj g v
  rw [hu] at hip
  rw [hv] at hjp
  have hcoarse := Bg.PathGeometry.dist_le_of_reduce (g.index y) (g.index x)
    (g.liftIndex u-g.liftIndex v) (by
      change (Periods.square g.coarse g.coarse).proj _ = _
      rw [map_sub, hip, hjp])
  rw [Bg.PathGeometry.dist_comm] at hcoarse
  have hcoarse' : (siteDist (g.index x) (g.index y) : ℝ) ≤
      stepNorm (g.liftIndex u-g.liftIndex v) := by exact_mod_cast hcoarse
  have h := (liftIndex_bounds g hg u v).1
  rw [hn] at h
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hcoarse' 2) (by positivity)).trans h

end SigmaModel.Pred.Distance
