module

public import SigmaModel.Defs.Gap.Vertex
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation

/-!
# Dependence on a union, for GapWallSeparation (P2:L5917–5920)

General fact: the dependence between `D` and `W₁ ∪ W₂` is bounded by the three dependences between
`D` and `W₁`, between `D ∪ W₁` and `W₂`, and between `W₁` and `W₂`. No disjointness is needed.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapWallSeparation

/-- Three comparisons with a product give the comparison for a union, P2:L5917–5920. -/
theorem jointTV_union_le {I X : Type*} [DecidableEq I] [MeasurableSpace X]
    (μ : Measure (I → X)) [IsProbabilityMeasure μ] (D W₁ W₂ : Finset I) :
    Gap.jointTV μ D (W₁ ∪ W₂) ≤
      Gap.jointTV μ (D ∪ W₁) W₂ + Gap.jointTV μ D W₁ + Gap.jointTV μ W₁ W₂ := by
  have hres : ∀ S : Finset I, Measurable (fun q : I → X => S.restrict q) :=
    fun S => Finset.measurable_restrict S
  have hmarg : ∀ S : Finset I, IsProbabilityMeasure (Gap.marginal μ S) := fun S =>
    (Measure.isProbabilityMeasure_map_iff (hres S).aemeasurable).mpr inferInstance
  have hpair : ∀ S T : Finset I,
      IsProbabilityMeasure (μ.map (fun q => (S.restrict q, T.restrict q))) := fun S T =>
    (Measure.isProbabilityMeasure_map_iff ((hres S).prodMk (hres T)).aemeasurable).mpr
      inferInstance
  have := hmarg D
  have := hmarg W₁
  have := hmarg W₂
  have := hpair D W₁
  -- gluing values on `W₁` and on `W₂`
  let glue : (W₁ → X) × (W₂ → X) → ((W₁ ∪ W₂ : Finset I) → X) := fun p x =>
    if h : x.1 ∈ W₁ then p.1 ⟨x.1, h⟩
    else p.2 ⟨x.1, (Finset.mem_union.mp x.2).resolve_left h⟩
  have hglue : Measurable glue := by
    refine measurable_pi_iff.mpr fun x => ?_
    by_cases h : x.1 ∈ W₁
    · simp only [glue, dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [glue, dite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_snd
  -- splitting values on `D ∪ W₁`
  let split : ((D ∪ W₁ : Finset I) → X) → (D → X) × (W₁ → X) := fun a =>
    (fun x => a ⟨x.1, Finset.mem_union_left _ x.2⟩,
      fun x => a ⟨x.1, Finset.mem_union_right _ x.2⟩)
  have hsplit : Measurable split :=
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  let k : ((D → X) × (W₁ → X)) × (W₂ → X) → (D → X) × ((W₁ ∪ W₂ : Finset I) → X) :=
    fun p => (p.1.1, glue (p.1.2, p.2))
  have hk : Measurable k :=
    measurable_fst.fst.prodMk (hglue.comp (measurable_fst.snd.prodMk measurable_snd))
  have hf : Measurable (k ∘ Prod.map split id) := hk.comp (hsplit.prodMap measurable_id)
  have hglueq : ∀ q : I → X, glue (W₁.restrict q, W₂.restrict q) = (W₁ ∪ W₂).restrict q := by
    intro q
    funext x
    simp only [glue, Finset.restrict, dite_eq_ite, ite_self]
  have hjoint : (μ.map (fun q => ((D ∪ W₁).restrict q, W₂.restrict q))).map
      (k ∘ Prod.map split id) = μ.map (fun q => (D.restrict q, (W₁ ∪ W₂).restrict q)) := by
    rw [Measure.map_map hf ((hres _).prodMk (hres _))]
    congr 1
    funext q
    exact Prod.ext rfl (hglueq q)
  have hfirst : ((Gap.marginal μ (D ∪ W₁)).prod (Gap.marginal μ W₂)).map
      (k ∘ Prod.map split id) =
      ((μ.map (fun q => (D.restrict q, W₁.restrict q))).prod (Gap.marginal μ W₂)).map k := by
    have := hmarg (D ∪ W₁)
    have h1 : (Gap.marginal μ (D ∪ W₁)).map split =
        μ.map (fun q => (D.restrict q, W₁.restrict q)) := by
      unfold Gap.marginal
      rw [Measure.map_map hsplit]
      · rfl
      · exact hres _
    rw [← Measure.map_map hk (hsplit.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hsplit measurable_id, Measure.map_id, h1]
  have hsecond : (((Gap.marginal μ D).prod (Gap.marginal μ W₁)).prod (Gap.marginal μ W₂)).map k =
      (Gap.marginal μ D).prod (((Gap.marginal μ W₁).prod (Gap.marginal μ W₂)).map glue) := by
    have hk' : k = Prod.map id glue ∘ MeasurableEquiv.prodAssoc := rfl
    rw [hk', ← Measure.map_map (measurable_id.prodMap hglue) MeasurableEquiv.prodAssoc.measurable,
      (measurePreserving_prodAssoc _ _ _).map_eq,
      ← Measure.map_prod_map _ _ measurable_id hglue, Measure.map_id]
  have hW : (μ.map (fun q => (W₁.restrict q, W₂.restrict q))).map glue =
      Gap.marginal μ (W₁ ∪ W₂) := by
    rw [Measure.map_map hglue ((hres _).prodMk (hres _))]
    exact congrArg (μ.map ·) (funext hglueq)
  have h1 : Bg.tv (μ.map (fun q => (D.restrict q, (W₁ ∪ W₂).restrict q)))
      (((μ.map (fun q => (D.restrict q, W₁.restrict q))).prod (Gap.marginal μ W₂)).map k) ≤
      Gap.jointTV μ (D ∪ W₁) W₂ := by
    rw [← hjoint, ← hfirst]
    exact Bg.TotalVariation.map _ _ hf
  have : IsProbabilityMeasure ((Gap.marginal μ D).prod (Gap.marginal μ W₁)) := inferInstance
  have h2 : Bg.tv
      (((μ.map (fun q => (D.restrict q, W₁.restrict q))).prod (Gap.marginal μ W₂)).map k)
      ((Gap.marginal μ D).prod (((Gap.marginal μ W₁).prod (Gap.marginal μ W₂)).map glue)) ≤
      Gap.jointTV μ D W₁ := by
    rw [← hsecond]
    refine (Bg.TotalVariation.map _ _ hk).trans ((Bg.TotalVariation.prod _ _ _ _).trans ?_)
    rw [Bg.TotalVariation.self, add_zero]
    exact le_rfl
  have h3 : Bg.tv
      ((Gap.marginal μ D).prod (((Gap.marginal μ W₁).prod (Gap.marginal μ W₂)).map glue))
      ((Gap.marginal μ D).prod (Gap.marginal μ (W₁ ∪ W₂))) ≤ Gap.jointTV μ W₁ W₂ := by
    have := hpair W₁ W₂
    have := hmarg (W₁ ∪ W₂)
    have : IsProbabilityMeasure (((Gap.marginal μ W₁).prod (Gap.marginal μ W₂)).map glue) :=
      (Measure.isProbabilityMeasure_map_iff hglue.aemeasurable).mpr inferInstance
    refine (Bg.TotalVariation.prod _ _ _ _).trans ?_
    rw [Bg.TotalVariation.self, zero_add, ← hW, Bg.TotalVariation.symm]
    exact Bg.TotalVariation.map _ _ hglue
  exact (Bg.TotalVariation.triangle _
      ((Gap.marginal μ D).prod (((Gap.marginal μ W₁).prod (Gap.marginal μ W₂)).map glue)) _).trans
    (add_le_add ((Bg.TotalVariation.triangle _
      (((μ.map (fun q => (D.restrict q, W₁.restrict q))).prod (Gap.marginal μ W₂)).map k)
      _).trans (add_le_add h1 h2)) h3)

end SigmaModel.GapWallSeparation
