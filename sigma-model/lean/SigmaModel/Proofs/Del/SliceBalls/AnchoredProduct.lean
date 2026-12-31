module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Product-area invariance at the unchanged base in `DelSliceBalls`, P2:L3939. -/

public section

namespace SigmaModel.DelSliceBalls

open MeasureTheory

/-- Coordinate maps may depend on a fixed anchor coordinate and preserve the product law. -/
theorem measurePreserving_anchored_pi {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (i : I)
    (T : (I → X) → I → X) (hT : Measurable T) (hi : ∀ q, T q i = q i)
    (G : X → I → X → X) (hG : ∀ b j, j ≠ i → MeasurePreserving (G b j) μ μ)
    (hcoord : ∀ q j, j ≠ i → T q j = G (q i) j (q j)) :
    MeasurePreserving T (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => X) (fun j => j = i)
  let ν₁ := @Measure.pi {j : I // j = i} (fun _ => X) (Subtype.fintype _) _ (fun _ => μ)
  let ν₂ := @Measure.pi {j : I // j ≠ i} (fun _ => X) (Subtype.fintype _) _ (fun _ => μ)
  have hE : MeasurePreserving E (Measure.pi fun _ => μ) (ν₁.prod ν₂) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) (fun j => j = i)
  let F (a : {j : I // j = i} → X) (b : {j : I // j ≠ i} → X) (j : {j : I // j ≠ i}) :=
    G (a ⟨i, rfl⟩) j (b j)
  have he (q : I → X) : E (T q) = ((E q).1, F (E q).1 (E q).2) := by
    apply Prod.ext
    · funext j
      change T q j = q j
      rw [j.property, hi]
    · funext j
      exact hcoord q j j.property
  have hFu : Measurable (Function.uncurry F) := by
    have hh : Function.uncurry F = fun z => (E (T (E.symm z))).2 := by
      funext z
      rw [he, E.apply_symm_apply]
      rfl
    rw [hh]
    exact measurable_snd.comp (E.measurable.comp (hT.comp E.symm.measurable))
  have hF (a : {j : I // j = i} → X) : (ν₂.map (F a)) = ν₂ := by
    let : Fintype {j : I // j ≠ i} := Subtype.fintype _
    exact (measurePreserving_pi _ _ (f := fun j => G (a ⟨i, rfl⟩) j.val)
      (fun j : {j : I // j ≠ i} => hG (a ⟨i, rfl⟩) j j.property)).map_eq
  have hp := (MeasurePreserving.id ν₁).skew_product hFu (ae_of_all _ hF)
  refine ((hE.symm E).comp (hp.comp hE)).congr hT (ae_of_all _ fun q => ?_)
  change E.symm ((E q).1, F (E q).1 (E q).2) = T q
  rw [← he, E.symm_apply_apply]

end SigmaModel.DelSliceBalls
