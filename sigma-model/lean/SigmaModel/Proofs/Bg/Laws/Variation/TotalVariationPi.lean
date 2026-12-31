module

public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation

/-!
# Total variation for finite products

`TotalVariationPi` bounds the sum of the replacement errors across blocks at L3836–L3843.


-/

public section

open MeasureTheory
open scoped ENNReal

universe u v

namespace SigmaModel.Bg
namespace TotalVariationPi

private theorem pi_update_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
    (m : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (m i)] (i : ι) (a : Measure (X i))
    [IsProbabilityMeasure a] :
    (a.prod (Measure.pi m)).map (fun p => Function.update p.2 i p.1)
      = Measure.pi (Function.update m i a) := by
  have inst : ∀ j, IsProbabilityMeasure (Function.update m i a j) := by
    intro j; by_cases h : j = i
    · subst h; simpa using ‹IsProbabilityMeasure a›
    · simpa [h] using ‹∀ i, IsProbabilityMeasure (m i)› j
  have hm : Measurable fun p : X i × (∀ j, X j) => Function.update p.2 i p.1 := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · subst h; simpa using measurable_fst
    · simpa [h, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun p : X i × (∀ j, X j) => Function.update p.2 i p.1) ⁻¹' (Set.univ.pi s) =
      s i ×ˢ (Set.univ.pi (Function.update s i Set.univ)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa
      · simpa [hj] using h2 j
  rw [this, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => Function.update m i a j (s j))
      (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [Finset.ne_of_mem_erase hj]

private theorem proofAux : TotalVariationPi.Stmt.{u, v} := by
  classical
  intro ι _ X _ μ ν
  let mix : Finset ι → ∀ i, ProbabilityMeasure (X i) := fun s i => if i ∈ s then ν i else μ i
  let P : Finset ι → ProbabilityMeasure (∀ i, X i) := fun s =>
    ⟨Measure.pi fun i => (mix s i : Measure (X i)), inferInstance⟩
  have key (s : Finset ι) :
      tv (P ∅ : Measure (∀ i, X i)) (P s) ≤ ∑ i ∈ s, tv (μ i : Measure (X i)) (ν i) := by
    induction s using Finset.induction_on with
    | empty => simp [TotalVariation.self]
    | insert i s hi ih =>
      have e1 : (P s : Measure (∀ i, X i)) = ((μ i : Measure (X i)).prod (P s : Measure _)).map
          (fun p => Function.update p.2 i p.1) := by
        change _ = ((μ i : Measure (X i)).prod
          (Measure.pi fun j => (mix s j : Measure (X j)))).map _
        rw [pi_update_eq (fun j => (mix s j : Measure (X j))) i (μ i)]
        change Measure.pi _ = _
        congr 1; funext j
        by_cases hj : j = i
        · subst hj; simp [mix, hi]
        · simp [hj]
      have e2 : (P (insert i s) : Measure (∀ i, X i)) =
          ((ν i : Measure (X i)).prod (P s : Measure _)).map
            (fun p => Function.update p.2 i p.1) := by
        change _ = ((ν i : Measure (X i)).prod
          (Measure.pi fun j => (mix s j : Measure (X j)))).map _
        rw [pi_update_eq (fun j => (mix s j : Measure (X j))) i (ν i)]
        change Measure.pi _ = _
        congr 1; funext j
        by_cases hj : j = i
        · subst hj; simp [mix]
        · simp [hj, mix]
      have hm : Measurable fun p : X i × (∀ j, X j) => Function.update p.2 i p.1 := by
        refine Measurable.of_eval fun j => ?_
        by_cases h : j = i
        · subst h; simpa using measurable_fst
        · simpa [h, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
      have step : tv (X := ∀ i, X i) (P s) (P (insert i s)) ≤ tv (X := X i) (μ i) (ν i) := by
        rw [e1, e2]
        refine (TotalVariation.map _ _ hm).trans ?_
        simpa only [TotalVariation.self, add_zero] using
          TotalVariation.prod (μ i : Measure (X i)) (ν i : Measure (X i))
            (P s : Measure (∀ j, X j)) (P s : Measure (∀ j, X j))
      have tri := TotalVariation.triangle (P ∅ : Measure (∀ j, X j)) (P s) (P (insert i s))
      rw [Finset.sum_insert hi, add_comm]
      exact tri.trans (add_le_add ih step)
  simpa [P, mix] using key Finset.univ

end TotalVariationPi

open TotalVariationPi in
theorem TotalVariationPi.proof : TotalVariationPi.Stmt := proofAux

end SigmaModel.Bg
