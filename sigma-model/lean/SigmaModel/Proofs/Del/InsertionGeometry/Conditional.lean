module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product measure under maps conditioned on an unchanged coordinate

A map of a finite product which keeps one coordinate and moves every other coordinate by a
measure preserving map depending on the kept one preserves the product measure. This is the
area preservation "given the unchanged base spin" of P2:L3939 and P2:L3992.
-/

public section

open MeasureTheory

namespace SigmaModel

/-- Conditioning on the coordinate `o`: the map keeps `q o`, and each other coordinate is
moved by `g i (q o)`, which preserves `μ i` for every value of `q o`. -/
theorem measurePreserving_pi_of_fixed_coordinate {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (o : ι) (g : ∀ i, α o → α i → α i)
    (hg : ∀ i, Measurable fun z : α o × α i => g i z.1 z.2)
    (hμ : ∀ i, i ≠ o → ∀ b, MeasurePreserving (g i b) (μ i) (μ i))
    (T : (∀ i, α i) → ∀ i, α i) (hfix : ∀ q, T q o = q o)
    (hmove : ∀ q i, i ≠ o → T q i = g i (q o) (q i)) :
    MeasurePreserving T (Measure.pi μ) (Measure.pi μ) := by
  classical
  -- `Fintype.subtypeEq` and `Subtype.fintype` give two forms of the same product measure.
  let : Fintype {i // i = o} := Subtype.fintype _
  have he := measurePreserving_piEquivPiSubtypeProd μ (fun i => i = o)
  have hF : Measurable (Function.uncurry
      (fun (a : ∀ i : {i // i = o}, α i) (r : ∀ i : {i // ¬ i = o}, α i)
        (i : {i // ¬ i = o}) => g i (a ⟨o, rfl⟩) (r i))) := by
    refine Measurable.of_eval fun i => ?_
    have h₁ : Measurable fun z : (∀ i : {i // i = o}, α i) × (∀ i : {i // ¬ i = o}, α i) =>
        (z.1 ⟨o, rfl⟩ : α o) :=
      (measurable_pi_apply (⟨o, rfl⟩ : {i // i = o})).comp measurable_fst
    have h₂ : Measurable fun z : (∀ i : {i // i = o}, α i) × (∀ i : {i // ¬ i = o}, α i) =>
        z.2 i := (measurable_pi_apply i).comp measurable_snd
    exact (hg i).comp (h₁.prodMk h₂)
  have hS := (MeasurePreserving.id (Measure.pi fun i : {i // i = o} => μ i)).skew_product hF
    (ae_of_all _ fun a => (measurePreserving_pi (fun i : {i // ¬ i = o} => μ i)
      (fun i : {i // ¬ i = o} => μ i) (fun i => hμ i i.2 (a ⟨o, rfl⟩))).map_eq)
  have h := (he.symm _).comp (hS.comp he)
  convert h using 1
  funext q i
  by_cases hi : i = o
  · subst hi
    simpa [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd] using hfix q
  · simpa [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi] using
      hmove q i hi

end SigmaModel
