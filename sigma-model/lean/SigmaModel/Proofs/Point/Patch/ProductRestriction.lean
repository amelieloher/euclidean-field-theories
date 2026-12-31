module

public import Mathlib.MeasureTheory.Constructions.Pi

/-! Restriction of probability products along an embedding, for L7615.
Adapted from `SigmaModel/Proofs/Spin/Smoothing/Patch.lean` in this repository. -/

public section

open MeasureTheory

namespace SigmaModel.PointPatch

theorem product_restriction {ι J E : Type*} [Fintype ι] [Fintype J]
    [MeasurableSpace E] (e : J ↪ ι) (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun v : ι → E => fun j => v (e j)) (Measure.pi μ)
      (Measure.pi fun j => μ (e j)) := by
  classical
  let : Fintype ↥(Set.range e) := Subtype.fintype (fun x => x ∈ Set.range e)
  let E₁ : J ≃ Set.range e := Equiv.ofInjective e e.injective
  have he (x : Set.range e) : e (E₁.symm x) = x.1 :=
    congrArg Subtype.val (E₁.apply_symm_apply x)
  have hprod := measurePreserving_piEquivPiSubtypeProd μ (fun x => x ∈ Set.range e)
  have hfst := measurePreserving_fst.comp hprod
  have hperm := measurePreserving_piCongrLeft (fun j => μ (e j)) E₁.symm
  simp_rw [he] at hperm
  convert hperm.comp hfst using 1
  funext v j
  have h := MeasurableEquiv.piCongrLeft_apply_apply E₁.symm
    (β := fun _ : J => E) (fun x => v x.1) (E₁ j)
  simpa [E₁, Function.comp_def, MeasurableEquiv.piEquivPiSubtypeProd_apply] using h.symm

end SigmaModel.PointPatch
