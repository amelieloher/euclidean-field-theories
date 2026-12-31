module

public import YMFlow.Defs.Measure
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# LinkRP: a skew translation of a Haar product preserves it
-/

public section

namespace YMFlow.M1.LinkRP

open YMFlow MeasureTheory

variable {N : ℕ}

/-- The coordinates in `p` are kept, the others are moved by a measure preserving map of `SU(N)` which
depends on the coordinates in `p` only; the product measure is preserved. -/
theorem skew_pi {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
    (φ : ι → (ι → SU N) → SU N → SU N)
    (hφm : ∀ i, Measurable fun q : (ι → SU N) × SU N => φ i q.1 q.2)
    (hdep : ∀ i (U U' : ι → SU N), (∀ j, p j → U j = U' j) → φ i U = φ i U')
    (hmp : ∀ i U, MeasurePreserving (φ i U) (haarSU N) (haarSU N)) :
    MeasurePreserving (fun (U : ι → SU N) i => if p i then U i else φ i U (U i))
      (Measure.pi fun _ => haarSU N) (Measure.pi fun _ => haarSU N) := by
  haveI := isProbabilityMeasure_haarSU N
  let ext : ({i // p i} → SU N) → ι → SU N := fun c j => if h : p j then c ⟨j, h⟩ else 1
  have hext : Measurable ext := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases hj : p j
    · simp only [ext, hj, dif_pos]
      exact measurable_pi_apply _
    · simp only [ext, hj, dif_neg, not_false_eq_true]
      exact measurable_const
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => haarSU N) p
  let g : ({i // p i} → SU N) → ({i // ¬p i} → SU N) → ({i // ¬p i} → SU N) :=
    fun c r i => φ i.1 (ext c) (r i)
  have hgm : Measurable (Function.uncurry g) := by
    refine measurable_pi_lambda _ fun i => ?_
    have h1 : Measurable fun q : ({i // p i} → SU N) × ({i // ¬p i} → SU N) =>
        ((ext q.1, q.2 i) : (ι → SU N) × SU N) :=
      (hext.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact (hφm i.1).comp h1
  have hg : ∀ c, MeasurePreserving (g c) (Measure.pi fun i : {i // ¬p i} => haarSU N)
      (Measure.pi fun i : {i // ¬p i} => haarSU N) := fun c =>
    measurePreserving_pi (fun _ => haarSU N) (fun _ => haarSU N) (f := fun i : {i // ¬p i} => φ i.1 (ext c))
      (fun i => hmp i.1 (ext c))
  have hsk := (MeasurePreserving.id (Measure.pi fun i : {i // p i} => haarSU N)).skew_product
    (μc := Measure.pi fun i : {i // ¬p i} => haarSU N) (g := g) hgm
    (ae_of_all _ fun c => (hg c).map_eq)
  have hT := he.symm.comp (hsk.comp he)
  convert hT using 1
  funext U i
  by_cases hi : p i
  · simp [hi, MeasurableEquiv.piEquivPiSubtypeProd]
  · simp only [hi, if_false, Function.comp_apply]
    show φ i U (U i) = (Equiv.piEquivPiSubtypeProd p fun _ => SU N).symm _ i
    rw [Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg hi]
    refine (congrFun (hdep i U (ext fun j => U j.1) fun j hj => ?_) (U i))
    simp [ext, hj]

end YMFlow.M1.LinkRP
