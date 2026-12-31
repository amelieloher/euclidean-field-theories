module

public import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Obs.Grid.IndexSpread

/-!
# Grid geometry for TorusStep and ParentSpread (L946, L1011, L1244-L1247)

A block centre is within one side length of its base site. The grid matrix scales lengths by the
side length.
-/

public section

open scoped Matrix

namespace SigmaModel.ObsTorus

theorem base_displacement {g : StepGrid} (hg : g.IsLawful) (x Y : Lattice) :
    euclNorm (x - g.mat *ᵥ Y) ≤ g.centreDist x Y + g.side := by
  let C (x : Lattice) : ℂ := ⟨x 0, x 1⟩
  let b : ℂ := ⟨g.centre Y 0, g.centre Y 1⟩
  have hd : ‖C x - b‖ = g.centreDist x Y := by
    simp [C, b, Complex.norm_def, Complex.normSq_apply, StepGrid.centreDist, pow_two]
  have hb : ‖b - C (g.mat *ᵥ Y)‖ = g.centreDist 0 0 := by
    rw [← norm_neg, neg_sub]
    simp [C, b, Complex.norm_def, Complex.normSq_apply, StepGrid.centreDist,
      StepGrid.centre, pow_two]
  rw [euclNorm_eq_complex]
  have he : C (x - g.mat *ᵥ Y) = (C x - b) + (b - C (g.mat *ᵥ Y)) := by
    rw [sub_add_sub_cancel]
    apply Complex.ext <;> simp [C]
  change ‖C (x - g.mat *ᵥ Y)‖ ≤ _
  rw [he]
  have hc := (IndexSpread.proof g hg 0 0).2.1
  rw [hg.origin] at hc
  exact (norm_add_le _ _).trans (by rw [hd, hb]; linarith)

theorem norm_mat {g : StepGrid} (hg : g.IsLawful) (Y : Lattice) :
    euclNorm (g.mat *ᵥ Y) = g.side * euclNorm Y := by
  simpa [StepGrid.centre, euclNorm, ← Int.cast_sub] using
    (IndexSpread.proof g hg 0 0).2.2 Y 0

theorem base_project {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {g : StepGrid} {T : Periods G} {T' : Periods G'} (hT : Periods.IsCoarse g T T')
    (Y : Lattice) : T.siteOf g T' (T'.proj Y) 0 = T.proj (g.mat *ᵥ Y) := by
  let L := T'.lift (T'.proj Y)
  have hp : T'.proj (L - Y) = 0 := by rw [map_sub, T'.proj_lift, sub_self]
  have hf := (hT (g.mat *ᵥ (L - Y))).mpr ⟨L - Y, hp, rfl⟩
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at hf
  simpa [Periods.siteOf, L] using hf

end SigmaModel.ObsTorus
