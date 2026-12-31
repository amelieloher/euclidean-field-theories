module

public import KPZ.Statements.Sec09a.Information
import KPZ.Proofs.Foundations.Information.Redraw
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Redrawing a noise and adding independent buffers

Use the redraw at fixed cut time in the proof of Lemma 9.6. Adding the independent
buffer variable costs no relative entropy. The reference law is the common law
of the construction with the crossing redrawn, regardless of the square indices.
-/

open Filter MeasureTheory ProbabilityTheory InformationTheory

namespace KPZ.PrescribedEnds

variable {Ω A G X B C : Type}
  [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace G]
  [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure B} [IsProbabilityMeasure P]
  {idx : Ω → X} {crossing : Ω → A} {past : Ω → G}

private theorem map_prod_redraw {f : X → A × B → C} (hf : ∀ x, Measurable (f x))
    (ν : Measure C) (hν : ∀ x, ((μ.map crossing).prod P).map (f x) = ν)
    (hi : Measurable idx) (hg : Measurable past) :
    (((μ.map (fun ω => (past ω, idx ω))).prod (μ.map crossing)).prod P).map
        (fun p => f p.1.1.2 (p.1.2, p.2)) = ν := by
  let H : (G × X) × (A × B) → C := fun p => f p.1.2 p.2
  have hf' : Measurable (fun p : X × (A × B) => f p.1 p.2) :=
    measurable_from_prod_countable_right (f := fun p : X × (A × B) => f p.1 p.2) hf
  have hH : Measurable H := hf'.comp (measurable_fst.snd.prodMk measurable_snd)
  let m := μ.map (fun ω => (past ω, idx ω))
  let n := μ.map crossing
  have hm : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff (hg.prodMk hi).aemeasurable).2 inferInstance
  have hassoc : MeasurePreserving (MeasurableEquiv.prodAssoc : ((G × X) × A) × B ≃ᵐ (G × X) × (A × B)) ((m.prod n).prod P)
      (m.prod (n.prod P)) := measurePreserving_prodAssoc m n P
  calc
    _ = (m.prod (n.prod P)).map H := by
      rw [← hassoc.map_eq, Measure.map_map hH hassoc.measurable]
      rfl
    _ = ν := by
      ext s hs
      rw [Measure.map_apply hH hs, Measure.prod_apply (hH hs)]
      have hsec (z : G × X) : (n.prod P) (Prod.mk z ⁻¹' (H ⁻¹' s)) = ν s := by
        rw [← hν z.2, Measure.map_apply (hf z.2) hs]
        rfl
      simp only [hsec, lintegral_const, measure_univ, mul_one]

/-- Passing to the spliced output costs at most the conditional mutual information of the redraw. -/
public theorem klDiv_map_redraw
    (hi : Measurable idx) (ha : Measurable crossing) (hg : Measurable past)
    (hind : IndepFun past crossing μ)
    {f : X → A × B → C} (hf : ∀ x, Measurable (f x))
    (ν : Measure C) (hν : ∀ x, ((μ.map crossing).prod P).map (f x) = ν) :
    klDiv ((μ.prod P).map (fun p => f (idx p.1) (crossing p.1, p.2))) ν ≤
      condMutualInfo μ idx (MeasurableSpace.comap crossing inferInstance)
        (MeasurableSpace.comap past inferInstance) := by
  let orig : Ω → (G × X) × A := fun ω => ((past ω, idx ω), crossing ω)
  let red := (μ.map (fun ω => (past ω, idx ω))).prod (μ.map crossing)
  let H : ((G × X) × A) × B → C := fun p => f p.1.1.2 (p.1.2, p.2)
  have ho : Measurable orig := (hg.prodMk hi).prodMk ha
  have hf' : Measurable (fun p : X × (A × B) => f p.1 p.2) :=
    measurable_from_prod_countable_right (f := fun p : X × (A × B) => f p.1 p.2) hf
  have hH : Measurable H := hf'.comp
    (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have he : ((μ.map orig).prod P).map H =
      (μ.prod P).map (fun p => f (idx p.1) (crossing p.1, p.2)) := by
    calc
      _ = ((μ.map orig).prod (P.map id)).map H := by rw [Measure.map_id]
      _ = _ := by
        rw [Measure.map_prod_map μ P ho measurable_id, Measure.map_map hH (ho.prodMap measurable_id)]
        rfl
  have hr : (red.prod P).map H = ν := map_prod_redraw hf ν hν hi hg
  rw [← he, ← hr, condMutualInfoRedraw Ω μ X A G idx crossing past hi ha hg hind]
  apply (klDiv_map_le _ _ hH).trans_eq
  change klDiv ((μ.map orig).prod P) (red.prod P) = klDiv (μ.map orig) red
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]

end KPZ.PrescribedEnds
