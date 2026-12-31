module

public import SigmaModel.Statements.Prob.Sampling
public import SigmaModel.Proofs.Prob.Sampler.ClosedGraphSelection

/-!
# Compact completion and sampling on admissible fibres

ProbCompactCompletion (P2:L4701) and ProbMeasurableSampler (P2:L4567).
Repair the kernel representation on each fibre's null set of inadmissible seeds.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel

theorem ProbCompactCompletion.proof : ProbCompactCompletion.Stmt := by
  intro A X _ _ _ _ _ _ _ D hD
  let p : (Prod.fst '' D) × X → A × X := fun q => (q.1.val, q.2)
  have hp : Continuous p := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  obtain ⟨f, hf, hmem⟩ := ProbSampler.exists_measurable_of_closed_graph
    (p ⁻¹' D) (hD.preimage hp) (by
      intro a
      obtain ⟨⟨b,y⟩, hy, hb⟩ := a.property
      refine ⟨y, ?_⟩
      change (a.val,y) ∈ D
      change b = a.val at hb
      rw [← hb]
      exact hy)
  exact ⟨f, hf, hmem⟩

theorem ProbMeasurableSampler.proof : ProbMeasurableSampler.Stmt := by
  classical
  intro A X _ _ _ _ _ _ _ K _ D hD hK
  rcases isEmpty_or_nonempty A with hA | hA
  · let F : A × unitInterval → X := fun p => isEmptyElim p.1
    refine ⟨F, ?_, fun a => isEmptyElim a⟩
    intro s _
    rw [Set.eq_empty_of_isEmpty (F ⁻¹' s)]
    exact MeasurableSet.empty
  have : Nonempty X := nonempty_of_isProbabilityMeasure (K (Classical.choice hA))
  have hnonempty (a : A) : ∃ x, (a,x) ∈ D := by
    by_contra hn
    have he : {x | (a,x) ∈ D} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hn ⟨x,hx⟩
    have hh := hK a
    rw [he, measure_empty] at hh
    exact zero_ne_one hh
  obtain ⟨f, hf, hmem⟩ := ProbSampler.exists_measurable_of_closed_graph D hD hnonempty
  obtain ⟨G, hG, hGK⟩ := K.exists_measurable_map_eq_unitInterval
  let good (p : A × unitInterval) : Prop := (p.1,G p.1 p.2) ∈ D
  have hg : MeasurableSet {p | good p} :=
    (measurable_fst.prodMk hG) hD.measurableSet
  let F (p : A × unitInterval) : X := if good p then G p.1 p.2 else f p.1
  refine ⟨F, Measurable.ite hg hG (hf.comp measurable_fst), fun a => ⟨?_, ?_⟩⟩
  · have hs : MeasurableSet {x | (a,x) ∈ D} :=
      hD.measurableSet.preimage measurable_prodMk_left
    have hGa : Measurable (G a) := hG.comp measurable_prodMk_left
    have hae : ∀ᵐ u ∂(volume : Measure unitInterval), good (a,u) := by
      apply (ae_iff_measure_eq ((hGa hs).nullMeasurableSet)).mpr
      rw [measure_univ, ← hK a, ← hGK a, Measure.map_apply hGa hs]
      rfl
    rw [← hGK a]
    apply Measure.map_congr
    filter_upwards [hae] with u hu
    exact ite_eq_left hu
  · intro u
    by_cases hu : good (a,u)
    · have hGood : (a, G a u) ∈ D := hu
      simpa only [F, ite_eq_left hu] using hGood
    · simpa [F, hu] using hmem a

end SigmaModel
