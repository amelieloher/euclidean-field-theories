module

public import SigmaModel.Defs.Gap.Vertex

/-!
# Events on successive windows against the product law (P2:L6003–6005)

A general fact for a probability law on a finite product: if each window is jointly close in
total variation to the union of the later windows, the probability that all window events occur
is at most the product of the probabilities, up to one error for each window.
Used by GapParallelProduct.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapParallelProduct

open Gap

variable {I X : Type*} [MeasurableSpace X]

/-- One comparison with the product of the marginals on two sets of coordinates. -/
theorem measure_inter_restrict_le (μ : Measure (I → X)) [IsProbabilityMeasure μ]
    (S T : Finset I) {A : Set (S → X)} {B : Set (T → X)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    μ (S.restrict ⁻¹' A ∩ T.restrict ⁻¹' B) ≤
      μ (S.restrict ⁻¹' A) * μ (T.restrict ⁻¹' B) + jointTV μ S T := by
  have hS : Measurable fun q : I → X => S.restrict q := Finset.measurable_restrict S
  have hT : Measurable fun q : I → X => T.restrict q := Finset.measurable_restrict T
  have : IsProbabilityMeasure (marginal μ T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hjoint : (μ.map (fun q => (S.restrict q, T.restrict q))) (A ×ˢ B) =
      μ (S.restrict ⁻¹' A ∩ T.restrict ⁻¹' B) := by
    rw [Measure.map_apply (hS.prodMk hT) (hA.prod hB)]
    rfl
  have hprod : (marginal μ S).prod (marginal μ T) (A ×ˢ B) =
      μ (S.restrict ⁻¹' A) * μ (T.restrict ⁻¹' B) := by
    rw [Measure.prod_prod]
    exact congrArg₂ (· * ·) (Measure.map_apply hS hA) (Measure.map_apply hT hB)
  have htv : (μ.map (fun q => (S.restrict q, T.restrict q))) (A ×ˢ B) -
      (marginal μ S).prod (marginal μ T) (A ×ˢ B) ≤ jointTV μ S T :=
    le_self_add.trans (le_iSup₂ (f := fun E (_ : MeasurableSet E) =>
      ((μ.map (fun q => (S.restrict q, T.restrict q))) E -
          (marginal μ S).prod (marginal μ T) E) +
        ((marginal μ S).prod (marginal μ T) E -
          (μ.map (fun q => (S.restrict q, T.restrict q))) E)) (A ×ˢ B) (hA.prod hB))
  rw [hjoint, hprod] at htv
  exact tsub_le_iff_left.mp htv

/-- Successive comparison with the product, from the last window backwards. -/
theorem measure_forall_le_prod [DecidableEq I] (μ : Measure (I → X)) [IsProbabilityMeasure μ]
    (m : ℕ) (W : ℕ → Finset I) (δ : ℝ≥0∞)
    (htv : ∀ i < m, jointTV μ (W i) ((Finset.Ico (i + 1) m).biUnion W) ≤ δ)
    (A : ∀ i, Set (W i → X)) (hA : ∀ i, MeasurableSet (A i)) :
    μ {q | ∀ i < m, (fun x : W i => q x) ∈ A i} ≤
      (∏ i ∈ Finset.range m, μ {q | (fun x : W i => q x) ∈ A i}) + m * δ := by
  set E : ℕ → Set (I → X) := fun i => (W i).restrict ⁻¹' A i with hE
  have key : ∀ k i, i + k = m →
      μ (⋂ j ∈ Finset.Ico i m, E j) ≤ (∏ j ∈ Finset.Ico i m, μ (E j)) + k * δ := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have h0 : Finset.Ico i m = ∅ := Finset.Ico_eq_empty (by omega)
      simp [h0]
    | succ k ih =>
      intro i hi
      have him : i < m := by omega
      set U := (Finset.Ico (i + 1) m).biUnion W with hU
      have hsub : ∀ j ∈ Finset.Ico (i + 1) m, W j ⊆ U := fun j hj =>
        Finset.subset_biUnion_of_mem W hj
      set B : Set (U → X) := {f | ∀ j (hj : j ∈ Finset.Ico (i + 1) m),
        (fun x : W j => f ⟨x.1, hsub j hj x.2⟩) ∈ A j} with hB
      have hBm : MeasurableSet B := by
        have he : B = ⋂ j, ⋂ hj : j ∈ Finset.Ico (i + 1) m,
            (fun (f : U → X) (x : W j) => f ⟨x.1, hsub j hj x.2⟩) ⁻¹' A j := by
          ext f
          simp [hB]
        rw [he]
        refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
        exact (measurable_pi_iff.mpr fun x => measurable_pi_apply _) (hA j)
      have hlater : (⋂ j ∈ Finset.Ico (i + 1) m, E j) = U.restrict ⁻¹' B := by
        ext q
        simp only [Set.mem_iInter]
        rfl
      have hsplit : (⋂ j ∈ Finset.Ico i m, E j) =
          (W i).restrict ⁻¹' A i ∩ U.restrict ⁻¹' B := by
        rw [← Finset.insert_Ico_add_one_left_eq_Ico him, Finset.set_biInter_insert, hlater]
      have hprod : (∏ j ∈ Finset.Ico i m, μ (E j)) =
          μ (E i) * ∏ j ∈ Finset.Ico (i + 1) m, μ (E j) :=
        Finset.prod_eq_prod_Ico_succ_bot him _
      have hrec := ih (i + 1) (by omega)
      rw [hlater] at hrec
      calc μ (⋂ j ∈ Finset.Ico i m, E j)
          ≤ μ (E i) * μ (U.restrict ⁻¹' B) + jointTV μ (W i) U := by
            rw [hsplit]
            exact measure_inter_restrict_le μ (W i) U (hA i) hBm
        _ ≤ μ (E i) * ((∏ j ∈ Finset.Ico (i + 1) m, μ (E j)) + k * δ) + δ :=
            add_le_add (mul_le_mul_right hrec _) (htv i him)
        _ = (∏ j ∈ Finset.Ico i m, μ (E j)) + μ (E i) * (k * δ) + δ := by
            rw [mul_add, hprod]
        _ ≤ (∏ j ∈ Finset.Ico i m, μ (E j)) + k * δ + δ :=
            add_le_add (add_le_add le_rfl (mul_le_of_le_one_left' prob_le_one)) le_rfl
        _ = (∏ j ∈ Finset.Ico i m, μ (E j)) + (k + 1 : ℕ) * δ := by
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  have hall : {q : I → X | ∀ i < m, (fun x : W i => q x) ∈ A i} =
      ⋂ j ∈ Finset.Ico 0 m, E j := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Ico, Nat.zero_le, true_and]
    rfl
  rw [hall, Finset.range_eq_Ico]
  exact key m 0 (Nat.zero_add m)

end SigmaModel.GapParallelProduct
