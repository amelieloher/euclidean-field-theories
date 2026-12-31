module

public import SigmaModel.Proofs.Drift.TorusIntegrals.PinnedMeasure

/-!
# Pinning the joint measure for DriftFiniteJointLaplace, L2217 and L2472

Adapted from this repository (sigma-model),
`SigmaModel/Proofs/Drift/TorusIntegrals/PinnedMeasure.lean`.

-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DriftFiniteJoint

open DriftTorus

noncomputable section

variable {X : Type} {n : ℕ}

private theorem product_rotate_preserving [Fintype X] (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    MeasurePreserving (rotConfig (ι := X) g) (productUnif X n) (productUnif X n) := by
  let : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
  exact MeasureTheory.measurePreserving_pi _ _
    (fun _ => Bg.SphereUniform.proof n g)

theorem integral_pin_measurable [Fintype X] [DecidableEq X] (hn : 0 < n) (o : X) (e : Sph n)
    {f : Config X n → ℝ} (hf : Measurable f)
    (hi : Integrable f (productUnif X n))
    (hr : ∀ g q, f (rotConfig g q) = f q) :
    (∫ q, f q ∂productUnif X n) =
      ∫ q, f (insertPin o e q) ∂productUnif (FreeSites o) n := by
  let := isProbabilityMeasure_sphUnif hn
  let D := {x : X // ¬ x ≠ o}
  let z : D := ⟨o, by simp⟩
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : X => Sph n) (fun x => x ≠ o)
  let P := productUnif (FreeSites o) n
  let Q := productUnif D n
  have hE : MeasurePreserving E.symm (P.prod Q) (productUnif X n) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : X => sphUnif n) (fun x => x ≠ o)).symm _
  let : IsProbabilityMeasure (productUnif X n) := by unfold productUnif; infer_instance
  let : IsProbabilityMeasure P := by unfold P productUnif; infer_instance
  let : IsProbabilityMeasure Q := by unfold Q productUnif; infer_instance
  have hh := hE.integrable_comp_emb E.symm.measurableEmbedding |>.mpr hi
  rw [← hE.integral_comp E.symm.measurableEmbedding f]
  change (∫ x, (f ∘ E.symm) x ∂P.prod Q) = _
  rw [integral_prod_symm (f ∘ E.symm) hh]
  have he (q : Config (FreeSites o) n) (v : Config D n) :
      E.symm (q,v) = insertPin o (v z) q := by
    funext x
    by_cases h : x ≠ o
    · simp [E, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, insertPin, h]
    · have hx : x = o := by simpa using h
      subst x
      simp [E, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, insertPin, z]
  have hconst (v : Config D n) :
      (∫ q, f (insertPin o (v z) q) ∂P) = ∫ q, f (insertPin o e q) ∂P := by
    let g := (ℝ ∙ ((e : Amb n) - (v z : Amb n)))ᗮ.reflection
    have hg : rotSpin g e = v z := by
      apply Subtype.ext
      exact Submodule.reflection_sub (by simp)
    have hp : Measure.map (rotConfig g) P = P :=
      (product_rotate_preserving (X := FreeSites o) g).map_eq
    have hme := (product_rotate_preserving (X := FreeSites o) g).measurable
    let j := fun q : Config (FreeSites o) n => f (insertPin o (v z) q)
    change (∫ q, j q ∂P) = _
    have hj : Measurable j := hf.comp (continuous_insertPin o (v z)).measurable
    rw [← (show (∫ q, j q ∂Measure.map (rotConfig g) P) = ∫ q, j q ∂P by rw [hp]),
      integral_map hme.aemeasurable hj.aestronglyMeasurable]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by
      change f (insertPin o (v z) (rotConfig g q)) = _
      rw [← hg, insertPin_rotate, hr]
  simp only [Function.comp_apply, he]
  rw [integral_congr_ae (Filter.Eventually.of_forall hconst), integral_const]
  simp [Measure.real, P]

end

end SigmaModel.DriftFiniteJoint
