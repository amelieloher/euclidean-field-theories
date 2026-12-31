module

public import Phi44Eps.Proofs.Foundations.TwoSided.Limit
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Main
import Phi44Eps.Proofs.Foundations.TwoSided.CondExp

/-!
# Independence of the later noise, and the conditional mean

Paper `paper/phi44eps.tex`, line 8398. `indepFun_past`: the fields `limit` at the times `a ≤ s` are functions of the initial fields and the noise before `s`, so they are independent of the increments after `s`.
`condExp_flow`: if `Y' = S r Y A`, where the noise `A` is independent of a σ-algebra for which `Y` is measurable, then the conditional mean of `f(Y')` is `(e^{r𝓛} f)(Y)`, by `DiffusionSemigroupOfDynamics`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Matrix

namespace Phi44Eps.Proofs.TwoSided

open Reversible Reversible.Wiener

/-- An independent first factor may be added to one of two independent functions of the second factor. -/
private theorem indepFun_prod_snd {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {ν : Measure α} [IsProbabilityMeasure ν] {Λ : Measure β}
    [IsProbabilityMeasure Λ] {b : β → γ} {a : β → δ} (hb : Measurable b) (ha : Measurable a) (h : IndepFun b a Λ) :
    IndepFun (fun ω : α × β => (ω.1, b ω.2)) (fun ω : α × β => a ω.2) (ν.prod Λ) := by
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hb.aemeasurable ha.aemeasurable).1 h
  have hpb : IsProbabilityMeasure (Λ.map b) := (Measure.isProbabilityMeasure_map_iff hb.aemeasurable).2 inferInstance
  have hpa : IsProbabilityMeasure (Λ.map a) := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance
  have h3 : MeasurePreserving (fun z => (b z, a z)) Λ ((Λ.map b).prod (Λ.map a)) := ⟨hb.prodMk ha, h2⟩
  have h4 : MeasurePreserving (fun ω : α × β => ((ω.1, b ω.2), a ω.2)) (ν.prod Λ) ((ν.prod (Λ.map b)).prod (Λ.map a)) :=
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ν (Λ.map b) (Λ.map a))).comp ((MeasurePreserving.id ν).prod h3)
  have h5 : MeasurePreserving (fun ω : α × β => (ω.1, b ω.2)) (ν.prod Λ) (ν.prod (Λ.map b)) := (MeasurePreserving.id ν).prod ⟨hb, rfl⟩
  have h6 : MeasurePreserving (fun ω : α × β => a ω.2) (ν.prod Λ) (Λ.map a) := MeasurePreserving.comp ⟨ha, rfl⟩ measurePreserving_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map h5.measurable.aemeasurable h6.measurable.aemeasurable, h5.map_eq, h6.map_eq]
  exact h4.map_eq

variable {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ}

/-- The fields up to the time `s` are independent of the increments of the noise after `s`. -/
public theorem indepFun_past {ι : Type} {U : ι → (X → ℝ) → ℝ} {S : ι → ℝ≥0 → (X → ℝ) → WienerPath X → X → ℝ} {c : ι → ℝ} (hS : ∀ i, IsStableFlow B (U i) (S i) (c i))
    (ν : Measure (ι → X → ℝ)) [IsProbabilityMeasure ν] (s : ℝ) :
    IndepFun (fun (ω : (ι → X → ℝ) × WienerPath (X ⊕ X)) (p : ι × Iic s) => limit (S p.1) (ω.1 p.1) ω.2 p.2) (fun ω => after s ω.2) (ν.prod (wienerMeasure (X ⊕ X))) := by
  have h1 := indepFun_prod_snd (ν := ν) (measurable_before (X := X) s) (measurable_after s) (indepFun_before_after s)
  let Ψ : (ι → X → ℝ) × WienerPath X → ι × Iic s → X → ℝ := fun q p => past (S p.1) s p.2 (q.1 p.1) q.2
  have hΨ : Measurable Ψ := by
    refine measurable_pi_iff.2 fun p => ?_
    have h2 : Measurable fun q : (ι → X → ℝ) × WienerPath X => (q.1 p.1, q.2) := ((measurable_pi_apply p.1).comp measurable_fst).prodMk measurable_snd
    exact (measurable_past (hS p.1) s p.2).comp h2
  have e : (fun (ω : (ι → X → ℝ) × WienerPath (X ⊕ X)) (p : ι × Iic s) => limit (S p.1) (ω.1 p.1) ω.2 p.2) = Ψ ∘ fun ω => (ω.1, before s ω.2) := by
    funext ω p
    exact limit_eq_past (hS p.1) p.2.2 _ _
  rw [e]
  exact h1.comp hΨ measurable_id

/-- The conditional mean of a function of the solution. -/
public theorem condExp_flow {U : (X → ℝ) → ℝ} {S : ℝ≥0 → (X → ℝ) → WienerPath X → X → ℝ} {c : ℝ} (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hS : IsStableFlow B U S c)
    {Ω : Type} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {A : Ω → WienerPath X} (hA : Measurable A) (hW : IsSiteNoise (fun x t ω => A ω t x) P)
    (hind : Indep m (MeasurableSpace.comap A inferInstance) P) {Y Y' : Ω → X → ℝ} (hY : Measurable[m] Y) (hlaw : HasLaw Y (gibbsMeasure U) P) (hlaw' : HasLaw Y' (gibbsMeasure U) P) {r : ℝ≥0}
    (hr : Y' =ᵐ[P] fun ω => S r (Y ω) (A ω)) {f : (X → ℝ) → ℝ} (hf : MemLp f 2 (gibbsMeasure U)) :
    P[fun ω => f (Y' ω) | m] =ᵐ[P] fun ω => diffusionSemigroup B (gibbsMeasure U) r hf.toLp (Y ω) := by
  have hp := hU.isProbabilityMeasure
  let f' := hf.aestronglyMeasurable.mk f
  have hf'm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hff' : f =ᵐ[gibbsMeasure U] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf' : MemLp f' 2 (gibbsMeasure U) := (memLp_congr_ae hff').1 hf
  have hLp : hf.toLp = hf'.toLp := (MemLp.toLp_eq_toLp_iff hf hf').2 hff'
  have hae {Z : Ω → X → ℝ} (hZ : HasLaw Z (gibbsMeasure U) P) {p : (X → ℝ) → Prop} (h : ∀ᵐ y ∂gibbsMeasure U, p y) : ∀ᵐ ω ∂P, p (Z ω) := by
    rw [← hZ.map_eq] at h
    exact ae_of_ae_map hZ.aemeasurable h
  have h1 : (fun ω => f (Y' ω)) =ᵐ[P] fun ω => f' (S r (Y ω) (A ω)) := by
    filter_upwards [hr, hae hlaw' hff'] with ω h2 h3
    rw [h3, h2]
  have hint : Integrable (fun ω => f (Y' ω)) P := by
    have h2 : Integrable f (P.map Y') := by
      rw [hlaw'.map_eq]
      exact hf.integrable one_le_two
    exact h2.comp_aemeasurable hlaw'.aemeasurable
  have h2 := condExp_of_indep hm hY hA hind (F := fun q : (X → ℝ) × WienerPath X => f' (S r q.1 q.2)) (hf'm.comp_measurable (hS.measurable r)) (hint.congr h1)
  have hflow : IsDiffusionFlow B U (fun x t ω => A ω t x) (fun ω u t => S t u (A ω)) P := ⟨hW, ae_of_all _ fun ω u => ⟨hS.start _ _, hS.solution _ _⟩⟩
  have h3 := (diffusionSemigroupOfDynamics X B U hB hU Ω P _).2 _ hflow f' hf' r
  rw [← hLp] at h3
  refine (condExp_congr_ae h1).trans (h2.trans ?_)
  filter_upwards [hae hlaw h3] with ω h4
  exact h4.2.symm

end Phi44Eps.Proofs.TwoSided
