module

public import SigmaModel.Statements.Bg.Sphere.Uniform

/-! # SphereUniform, SphereUniformSupport, and ProductRotation (L208, L5731, L6151).

Part of this file is a port of balaban-lean, `Balaban/Model/SphereMeasure.lean`, under
Apache-2.0 (`LICENSE`); the declaration names it. -/

public section

open MeasureTheory
open scoped Pointwise

namespace SigmaModel.Bg

/-- Port of balaban-lean, Balaban/Model/SphereMeasure.lean, under Apache-2.0 (LICENSE). -/
theorem SphereUniform.proof : SphereUniform.Stmt := by
  intro n g
  have hcont : Continuous (rotSpin g) :=
    (g.continuous.comp continuous_subtype_val).subtype_mk (fun q => (rotSpin g q).property)
  have hg := hcont.measurable
  have hc (s : Set (Sph n)) :
      Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (rotSpin g ⁻¹' s) : Set (Amb n)) =
        g ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s : Set (Amb n))) := by
    ext x
    constructor
    · rintro ⟨a, ha, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨a, ha, g w.1, ⟨rotSpin g w, hw, rfl⟩, by simp⟩
    · rintro ⟨a, ha, _, ⟨w, hw, rfl⟩, hx⟩
      refine ⟨a, ha, g.symm w.1, ⟨rotSpin g.symm w, ?_, rfl⟩, ?_⟩
      · simpa [rotSpin] using hw
      · apply g.injective
        simpa using hx
  have hmap : (volume : Measure (Amb n)).toSphere.map (rotSpin g) =
      (volume : Measure (Amb n)).toSphere := by
    ext s hs : 1
    rw [Measure.map_apply hg hs, Measure.toSphere_apply' _ (hs.preimage hg),
      Measure.toSphere_apply' _ hs, hc]
    congr 1
    have hvol : MeasurePreserving g.toHomeomorph.toMeasurableEquiv
        (volume : Measure (Amb n)) volume := g.measurePreserving
    exact hvol.measure_preimage_equiv _
  refine ⟨hg, ?_⟩
  rw [sphUnif, SigmaModel.normalize, Measure.map_smul _ hg.aemeasurable, hmap]

theorem SphereUniformSupport.proof : SphereUniformSupport.Stmt := by
  intro n hn
  have : (sphUnif n).IsOpenPosMeasure := by
    unfold sphUnif SigmaModel.normalize
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  refine ⟨Measure.support_eq_univ, fun {ι} _ => ?_⟩
  unfold productUnif
  have hs : ∀ _ : ι, SigmaFinite (sphUnif n) := fun _ => inferInstance
  have hp : ∀ _ : ι, (sphUnif n).IsOpenPosMeasure := fun _ => inferInstance
  have := Measure.pi.isOpenPosMeasure (fun _ : ι => sphUnif n)
  exact Measure.support_eq_univ

theorem ProductRotation.proof : ProductRotation.Stmt := by
  intro ι _ n g
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  exact measurePreserving_pi (fun _ : ι => sphUnif n) (fun _ => sphUnif n)
    (fun i => SphereUniform.proof n (g i))

end SigmaModel.Bg
