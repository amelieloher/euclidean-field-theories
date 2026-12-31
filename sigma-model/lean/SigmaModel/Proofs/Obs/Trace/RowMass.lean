module

public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-! Mass of an absolutely summable row under a kernel product (L897). -/

public section

namespace SigmaModel.ObsTrace

theorem kerMul_mass {X Y Z : Type} {K : X → Y → ℝ} {P : Y → Z → ℝ}
    (hK : ObsFold.AbsBound K) (hP : ObsFold.AbsBound P)
    (hrow : ∀ y, HasSum (P y) 1) (x : X) :
    HasSum (kerMul K P x) (∑' y, K x y) := by
  have hs : Summable (Function.uncurry fun y z => K x y * P y z) :=
    (hK.rowProduct hP x).of_norm
  have hy : Summable (fun z => ∑' y, K x y * P y z) := hs.prod_symm.prod
  have he : (∑' z, ∑' y, K x y * P y z) = ∑' y, K x y := by
    rw [Summable.tsum_comm (f := fun y z => K x y * P y z) hs]
    simp only [tsum_mul_left, fun y => (hrow y).tsum_eq, mul_one]
  rw [← he]
  exact hy.hasSum

end SigmaModel.ObsTrace
