module

public import Phi44.Statements.Foundations.Fnd.GPPS.InfiniteVolume
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! # Cylinder approximation for localized current insertions -/

open Filter MeasureTheory
open scoped ENNReal NNReal symmDiff Topology

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS

private def currentCylinders : Set (Set (TangledPair Site)) :=
  {E | MeasurableSet E ∧ IsCurrentCylinder E}

private theorem currentCylinders_isSetRing : IsSetRing currentCylinders := by
  classical
  refine ⟨⟨MeasurableSet.empty, ∅, ∅, fun _ _ _ _ => Iff.rfl⟩, ?_, ?_⟩
  · intro E F hE hF
    obtain ⟨A, X, hA⟩ := hE.2
    obtain ⟨B, Y, hB⟩ := hF.2
    refine ⟨hE.1.union hF.1, A ∪ B, X ∪ Y, fun p q he hs => ?_⟩
    exact or_congr
      (hA p q (fun e h => he e (Finset.mem_union_left _ h)) (fun x h => hs x (Finset.mem_union_left _ h)))
      (hB p q (fun e h => he e (Finset.mem_union_right _ h)) (fun x h => hs x (Finset.mem_union_right _ h)))
  · intro E F hE hF
    obtain ⟨A, X, hA⟩ := hE.2
    obtain ⟨B, Y, hB⟩ := hF.2
    refine ⟨hE.1.diff hF.1, A ∪ B, X ∪ Y, fun p q he hs => ?_⟩
    exact and_congr
      (hA p q (fun e h => he e (Finset.mem_union_left _ h)) (fun x h => hs x (Finset.mem_union_left _ h)))
      (not_congr (hB p q (fun e h => he e (Finset.mem_union_right _ h))
        (fun x h => hs x (Finset.mem_union_right _ h))))

private theorem currentCylinders_generate :
    MeasurableSpace.generateFrom currentCylinders = (inferInstance : MeasurableSpace (TangledPair Site)) := by
  classical
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le fun _ h => h.1
  · have hId : @Measurable (TangledPair Site) (TangledPair Site) (MeasurableSpace.generateFrom currentCylinders) inferInstance id := by
      have h₁ (e : Edge (Option Site)) : @Measurable (TangledPair Site) ℕ
          (MeasurableSpace.generateFrom currentCylinders) inferInstance (fun q => q.1.1 e) := by
        intro A hA
        refine MeasurableSpace.measurableSet_generateFrom ⟨
          ((measurable_pi_apply e).comp (measurable_fst.comp measurable_fst)) hA, ?_⟩
        exact ⟨{e}, ∅, fun p q h _ => by
          change p.1.1 e ∈ A ↔ q.1.1 e ∈ A
          rw [(h e (Finset.mem_singleton_self e)).1]⟩
      have h₂ (e : Edge (Option Site)) : @Measurable (TangledPair Site) ℕ
          (MeasurableSpace.generateFrom currentCylinders) inferInstance (fun q => q.1.2 e) := by
        intro A hA
        refine MeasurableSpace.measurableSet_generateFrom ⟨
          ((measurable_pi_apply e).comp (measurable_snd.comp measurable_fst)) hA, ?_⟩
        exact ⟨{e}, ∅, fun p q h _ => by
          change p.1.2 e ∈ A ↔ q.1.2 e ∈ A
          rw [(h e (Finset.mem_singleton_self e)).2]⟩
      have h₃ (x : Site) (u v : ColouredPort Site) : @Measurable (TangledPair Site) Bool
          (MeasurableSpace.generateFrom currentCylinders) inferInstance (fun q => q.2 x u v) := by
        intro A hA
        have hf : Measurable (fun q : TangledPair Site => q.2 x u v) :=
          (measurable_pi_apply v).comp ((measurable_pi_apply u).comp
            ((measurable_pi_apply x).comp measurable_snd))
        refine MeasurableSpace.measurableSet_generateFrom ⟨hf hA, ?_⟩
        exact ⟨∅, {x}, fun p q _ h => by
          change p.2 x u v ∈ A ↔ q.2 x u v ∈ A
          rw [h x (Finset.mem_singleton_self x)]⟩
      change @Measurable (TangledPair Site) (TangledPair Site) (MeasurableSpace.generateFrom currentCylinders) inferInstance
        (fun q => ((q.1.1, q.1.2), q.2))
      let m : MeasurableSpace (TangledPair Site) := MeasurableSpace.generateFrom currentCylinders
      apply Measurable.prodMk
      · apply Measurable.prodMk
        · exact Measurable.of_eval h₁
        · exact Measurable.of_eval h₂
      · apply Measurable.of_eval
        intro x
        apply Measurable.of_eval
        intro u
        exact Measurable.of_eval (h₃ x u)
    simpa only [MeasurableSpace.comap_id] using hId.comap_le

/-- Comparison on measurable cylinders extends to all measurable sets. -/
public theorem measure_le_of_cylinders (μ ν : Measure (TangledPair Site)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ E, MeasurableSet E → IsCurrentCylinder E → μ E ≤ ν E) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro E hE
  have hcover : ∃ D : Set (Set (TangledPair Site)), D.Countable ∧ D ⊆ currentCylinders ∧ (μ + ν) (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    intro S hS
    obtain rfl := Set.mem_singleton_iff.mp hS
    exact ⟨MeasurableSet.univ, ∅, ∅, fun _ _ _ _ => Iff.rfl⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨C, hC, hδ⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    currentCylinders_isSetRing hcover currentCylinders_generate.symm hE
      (ENNReal.div_pos (show (ε : ℝ≥0∞) ≠ 0 from ENNReal.coe_ne_zero.mpr hε.ne') (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  have hμ : μ (C ∆ E) ≤ (ε : ℝ≥0∞) / 2 := by
    have := hδ.le
    rw [Measure.add_apply] at this
    exact le_trans le_self_add this
  have hν : ν (C ∆ E) ≤ (ε : ℝ≥0∞) / 2 := by
    have := hδ.le
    rw [Measure.add_apply] at this
    exact le_trans le_add_self this
  have hsub₁ : E ⊆ C ∪ (C ∆ E) := by
    intro q hq
    exact or_iff_not_imp_left.mpr fun hn => Or.inr ⟨hq, hn⟩
  have hsub₂ : C ⊆ E ∪ (C ∆ E) := by
    intro q hq
    exact or_iff_not_imp_left.mpr fun hn => Or.inl ⟨hq, hn⟩
  calc
    μ E ≤ μ C + μ (C ∆ E) := (measure_mono hsub₁).trans (measure_union_le _ _)
    _ ≤ ν C + (ε : ℝ≥0∞) / 2 := add_le_add (h C hC.1 hC.2) hμ
    _ ≤ (ν E + (ε : ℝ≥0∞) / 2) + (ε : ℝ≥0∞) / 2 :=
      add_le_add ((measure_mono hsub₂).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl hν))) le_rfl
    _ = ν E + ε := by rw [add_assoc, ENNReal.add_halves]

/-- A comparison for a local modification passes from finite volume to
the limiting law, including for measurable tests of the full configuration. -/
public theorem limit_modification_comparison {g lam : ℝ} {ρ : TanglingFamily}
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P)
    {A : Set (TangledPair Site)} (hA : MeasurableSet A) (hAc : IsCurrentCylinder A)
    {f : TangledPair Site → TangledPair Site} (hf : Measurable f)
    (hfc : ∀ E, IsCurrentCylinder E → IsCurrentCylinder (f ⁻¹' E))
    {c : ℝ≥0} (h : ∀ E, MeasurableSet E → IsCurrentCylinder E →
      ∀ᶠ r in Filter.atTop, (c : ℝ≥0∞) * mixedLaw g lam ρ r (A ∩ f ⁻¹' E) ≤
        mixedLaw g lam ρ r E) :
    (c : ℝ≥0∞) • (P.restrict A).map f ≤ P := by
  have := hP.1
  have : IsFiniteMeasure ((c : ℝ≥0∞) • (P.restrict A).map f) := by
    change IsFiniteMeasure (c • (P.restrict A).map f)
    infer_instance
  apply measure_le_of_cylinders _ _
  intro E hE hEc
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hf hE, Measure.restrict_apply (hf hE),
    Set.inter_comm]
  have hpre : IsCurrentCylinder (A ∩ f ⁻¹' E) :=
    (currentCylinders_isSetRing.inter_mem ⟨hA, hAc⟩ ⟨hf hE, hfc E hEc⟩).2
  exact le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.const_mul (hP.2.2 _ (hA.inter (hf hE)) hpre)
      (Or.inr ENNReal.coe_ne_top)) (hP.2.2 E hE hEc) (h E hE hEc)

end Phi44.Proofs.GPPSCluster
