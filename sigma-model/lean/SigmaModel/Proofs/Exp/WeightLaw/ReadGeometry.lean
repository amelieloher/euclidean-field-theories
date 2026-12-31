module

public import SigmaModel.Defs.Exp.Weight

/-! # Geometry of the finite selection read sets at fixed scales (L7073–L7085). -/

public section

namespace SigmaModel.WeightLaw

variable {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜'] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The finite support of any label is determined by the grid, periods and fine block scale.
This is independent of all kernel, polynomial and input-family data. -/
theorem support_eq_of_scales (X : StepOn 𝕜 n G G') (Y : StepOn 𝕜' n G G')
    (hg : X.g = Y.g) (hT : X.T = Y.T) (hT' : X.T' = Y.T') (hM : X.M = Y.M)
    (l : StepLabel G G') : X.supp l = Y.supp l := by
  classical
  cases l <;> simp [StepOn.supp, StepOn.place, hg,hT,hT',hM]

/-- The union of the label supports is fixed at common scales. -/
theorem selection_support_eq_of_scales (X : StepOn 𝕜 n G G') (Y : StepOn 𝕜' n G G')
    (hg : X.g = Y.g) (hT : X.T = Y.T) (hT' : X.T' = Y.T') (hM : X.M = Y.M)
    (C : Finset (StepLabel G G')) : X.selections.support C = Y.selections.support C := by
  classical
  change C.biUnion X.supp = C.biUnion Y.supp
  exact Finset.biUnion_congr rfl fun l _ => support_eq_of_scales X Y hg hT hT' hM l

/-- The geometry of the free, fixed, selected-row and drawn sets is common at fixed scales. -/
theorem sampling_sets_eq_of_scales (X : StepOn 𝕜 n G G') (Y : StepOn 𝕜' n G G')
    (hg : X.g = Y.g) (hT : X.T = Y.T) (hT' : X.T' = Y.T') (hM : X.M = Y.M)
    (B : Finset G') (m : Finset (Mark G G')) :
    X.sites B = Y.sites B ∧ X.edges B = Y.edges B ∧ X.fixed B m = Y.fixed B m ∧
      X.free B m = Y.free B m ∧ X.rows B m = Y.rows B m ∧ X.drawn B m = Y.drawn B m := by
  classical
  simp only [StepOn.sites,StepOn.edges,StepOn.fixed,StepOn.free,StepOn.rows,StepOn.drawn,
    StepOn.Near, hg,hT,hT',hM]
  exact ⟨trivial,trivial,rfl,rfl,rfl,rfl⟩

end SigmaModel.WeightLaw


