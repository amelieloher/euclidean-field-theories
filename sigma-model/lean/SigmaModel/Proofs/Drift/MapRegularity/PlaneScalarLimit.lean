module

public import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
public import SigmaModel.Proofs.Drift.MapRegularity.FiberLimit
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Scalar covariance limits on square quotients, L2302 and L2343

A lifted covariance row is block-translation invariant, so its
periodization uses the same fixed displacement values.
-/

public section

open Filter
open scoped Matrix Topology

namespace SigmaModel.DriftMapRegularity

theorem growing_covariance_fold {C : Lattice → Lattice → ℝ}
    (N : ℕ → ℕ) [∀ s, NeZero (N s)] (hN : Tendsto N atTop atTop)
    (x y : Lattice) (hAbs : Summable (fun z => |C x z|))
    (hshift : ∀ s a z, (Periods.square (N s) (N s)).proj a = 0 →
      C (x + a) (z + a) = C x z) :
    Tendsto (fun s =>
      let P := Periods.square (N s) (N s)
      foldKernel P.lift P.proj C (P.proj x) (P.proj y)) atTop (𝓝 (C x y)) := by
  refine (tendsto_fiber_sum (C x) hAbs
    (fun s z => (Periods.square (N s) (N s)).proj z =
      (Periods.square (N s) (N s)).proj y) y
    (fun z => eventually_same_projection N hN z y)).congr fun s => ?_
  let P := Periods.square (N s) (N s)
  let a := P.lift (P.proj x) - x
  have ha : P.proj a = 0 := by simp [a, P.proj_lift]
  let e : {z : Lattice // P.proj z = P.proj y} ≃ {z : Lattice // P.proj z = P.proj y} :=
    { toFun := fun z => ⟨z.val + a, by simp [a, z.property, P.proj_lift]⟩
      invFun := fun z => ⟨z.val - a, by simp [a, z.property, P.proj_lift]⟩
      left_inv := fun z => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun z => Subtype.ext (sub_add_cancel _ _) }
  change _ = foldKernel P.lift P.proj C (P.proj x) (P.proj y)
  unfold foldKernel
  conv_rhs => rw [← e.tsum_eq]
  apply tsum_congr
  intro z
  change C x z.val = C (P.lift (P.proj x)) (z.val + a)
  have he : P.lift (P.proj x) = x + a := by simp [a]
  rw [he, hshift s a z.val ha]

end SigmaModel.DriftMapRegularity
