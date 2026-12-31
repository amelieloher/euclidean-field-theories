module

public import SigmaModel.Proofs.Stiff.RegularSize.PotentialAddition
import SigmaModel.Proofs.Drift.Ward.Jets

/-! # Pure observation slices of conditional jets (P2:L2654–2666) -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff

/-- Freezing the second argument is an affine pullback on the first. -/
theorem iteratedFDeriv_frozen_second {E Z F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {G : E × Z → F} {x : E} {z : Z} (hG : ContDiffAt ℝ n G (x,z)) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun w => G (w,z)) x v =
      iteratedFDeriv ℝ n G (x,z) (fun i => (v i,0)) := by
  let L := ContinuousLinearMap.inl ℝ E Z
  let f := fun p : E × Z => G ((0,z) + p)
  have he : (fun w => G (w,z)) = f ∘ L := by
    funext w
    simp [f, L, Function.comp_apply]
  have hf : ContDiffAt ℝ n f (L x) := by
    apply (show ContDiffAt ℝ n G ((0,z) + L x) by simpa [L] using hG).comp
    exact contDiffAt_const.add contDiffAt_id
  rw [he, DriftWard.iterated_linear_precomp L hf,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change (iteratedFDeriv ℝ n (fun p => G ((0,z) + p)) (L x)) _ = _
  rw [iteratedFDeriv_comp_add_left]
  simp only [L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero]

/-- A conditional jet with only coarse labels is the observation jet at fixed coordinates. -/
theorem conditionalJet_all_coarse {g : Grid} {d k : ℕ}
    (F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ)
    (V : Config g.Y (d+1)) (z : EuclidCoords g.X d)
    (I : Fin k → g.Y) (v : Fin k → Amb (d+1))
    (hF : ContDiffAt ℝ k (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => F V' p.2) p.1) (fun y => (V y : Amb (d+1)), z)) :
    conditionalJet F V z (Sum.inr ∘ I) (fun i => (0,v i)) =
      jet (fun V' => F V' z) V I v := by
  unfold conditionalJet jet
  exact (iteratedFDeriv_frozen_second hF (fun i => Pi.single (I i) (v i))).symm

end SigmaModel.RegularSizeEstimate
