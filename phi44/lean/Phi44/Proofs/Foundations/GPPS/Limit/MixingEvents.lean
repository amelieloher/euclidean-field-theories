module

public import Phi44.Statements.Foundations.Fnd.GPPS.InfiniteVolume
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! # From mixing on current cylinders to mixing on measurable events -/

open Filter MeasureTheory
open scoped ENNReal symmDiff Topology

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private abbrev Pair := TangledPair Site

private def currentCylinders : Set (Set Pair) :=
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
    MeasurableSpace.generateFrom currentCylinders = (inferInstance : MeasurableSpace Pair) := by
  classical
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le fun _ h => h.1
  · have hId : @Measurable Pair Pair (MeasurableSpace.generateFrom currentCylinders) inferInstance id := by
      have h₁ (e : Edge (Option Site)) : @Measurable Pair ℕ
          (MeasurableSpace.generateFrom currentCylinders) inferInstance (fun q => q.1.1 e) := by
        intro A hA
        refine MeasurableSpace.measurableSet_generateFrom ⟨
          ((measurable_pi_apply e).comp (measurable_fst.comp measurable_fst)) hA, ?_⟩
        exact ⟨{e}, ∅, fun p q h _ => by
          change p.1.1 e ∈ A ↔ q.1.1 e ∈ A
          rw [(h e (Finset.mem_singleton_self e)).1]⟩
      have h₂ (e : Edge (Option Site)) : @Measurable Pair ℕ
          (MeasurableSpace.generateFrom currentCylinders) inferInstance (fun q => q.1.2 e) := by
        intro A hA
        refine MeasurableSpace.measurableSet_generateFrom ⟨
          ((measurable_pi_apply e).comp (measurable_snd.comp measurable_fst)) hA, ?_⟩
        exact ⟨{e}, ∅, fun p q h _ => by
          change p.1.2 e ∈ A ↔ q.1.2 e ∈ A
          rw [(h e (Finset.mem_singleton_self e)).2]⟩
      have h₃ (x : Site) (u v : ColouredPort Site) : @Measurable Pair Bool
          (MeasurableSpace.generateFrom currentCylinders) inferInstance (fun q => q.2 x u v) := by
        intro A hA
        have hf : Measurable (fun q : Pair => q.2 x u v) :=
          (measurable_pi_apply v).comp ((measurable_pi_apply u).comp
            ((measurable_pi_apply x).comp measurable_snd))
        refine MeasurableSpace.measurableSet_generateFrom ⟨hf hA, ?_⟩
        exact ⟨∅, {x}, fun p q _ h => by
          change p.2 x u v ∈ A ↔ q.2 x u v ∈ A
          rw [h x (Finset.mem_singleton_self x)]⟩
      change @Measurable Pair Pair (MeasurableSpace.generateFrom currentCylinders) inferInstance
        (fun q => ((q.1.1, q.1.2), q.2))
      let m : MeasurableSpace Pair := MeasurableSpace.generateFrom currentCylinders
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

/-- The measurable cylinders determine a probability law on raw coordinates. -/
public theorem measure_eq_of_current_cylinders (P Q : Measure (TangledPair Site))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ C, MeasurableSet C → IsCurrentCylinder C → P C = Q C) : P = Q := by
  apply Measure.ext_of_generateFrom_of_cover (T := {Set.univ}) currentCylinders_generate.symm
    (Set.countable_singleton _) (fun s hs t ht _ => currentCylinders_isSetRing.inter_mem hs ht) (by simp)
  · intro t ht
    obtain rfl := Set.mem_singleton_iff.mp ht
    exact measure_ne_top _ _
  · intro t ht s hs
    obtain rfl := Set.mem_singleton_iff.mp ht
    simpa only [Set.inter_univ] using h s hs.1 hs.2
  · intro t ht
    obtain rfl := Set.mem_singleton_iff.mp ht
    simp

private theorem approximate_cylinder (P : Measure Pair) [IsProbabilityMeasure P]
    {E : Set Pair} (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, MeasurableSet C ∧ IsCurrentCylinder C ∧ P.real (C ∆ E) < ε := by
  have hcover : ∃ D : Set (Set Pair), D.Countable ∧ D ⊆ currentCylinders ∧ P (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    intro S hS
    obtain rfl := Set.mem_singleton_iff.mp hS
    exact ⟨MeasurableSet.univ, ∅, ∅, fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨C, hC, hδ⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    currentCylinders_isSetRing hcover currentCylinders_generate.symm hE (ENNReal.ofReal_pos.mpr hε)
  exact ⟨C, hC.1, hC.2, ENNReal.toReal_lt_of_lt_ofReal hδ⟩

private theorem abs_inter_measures_sub (P : Measure Pair) [IsProbabilityMeasure P]
    {C D E F : Set Pair} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    |P.real (C ∩ D) - P.real (E ∩ F)| ≤ P.real (C ∆ E) + P.real (D ∆ F) := by
  refine (abs_measureReal_sub_le_measureReal_symmDiff (hC.inter hD).nullMeasurableSet (hE.inter hF).nullMeasurableSet).trans ?_
  have hsub : (C ∩ D) ∆ (E ∩ F) ⊆ (C ∆ E) ∪ (D ∆ F) := by
    intro q hq
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hq ⊢
    tauto
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private theorem abs_product_measures_sub (P : Measure Pair) [IsProbabilityMeasure P]
    {C D E F : Set Pair} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    |P.real C * P.real D - P.real E * P.real F| ≤ P.real (C ∆ E) + P.real (D ∆ F) := by
  have hCpos : 0 ≤ P.real C := ENNReal.toReal_nonneg
  have hFpos : 0 ≤ P.real F := ENNReal.toReal_nonneg
  have hCle : P.real C ≤ 1 := by rw [← probReal_univ (μ := P)]; exact measureReal_mono (Set.subset_univ _)
  have hFle : P.real F ≤ 1 := by rw [← probReal_univ (μ := P)]; exact measureReal_mono (Set.subset_univ _)
  have hh : P.real C * P.real D - P.real E * P.real F =
      (P.real C - P.real E) * P.real F + P.real C * (P.real D - P.real F) := by ring
  rw [hh]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hCpos, abs_of_nonneg hFpos]
  calc
    _ ≤ |P.real C - P.real E| * 1 + 1 * |P.real D - P.real F| := by gcongr
    _ ≤ _ := by
      rw [mul_one, one_mul]
      exact add_le_add (abs_measureReal_sub_le_measureReal_symmDiff hC.nullMeasurableSet hE.nullMeasurableSet)
        (abs_measureReal_sub_le_measureReal_symmDiff hD.nullMeasurableSet hF.nullMeasurableSet)

/-- Translation is measurable on the raw product coordinates. -/
public theorem measurable_shift_tangled (a : Site) : Measurable (shiftTangled a) := by
  unfold shiftTangled
  dsimp only
  apply Measurable.prodMk
  · apply Measurable.prodMk
    · exact Measurable.of_eval fun e =>
        (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
    · exact Measurable.of_eval fun e =>
        (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  · exact Measurable.of_eval fun x => Measurable.of_eval fun p => Measurable.of_eval fun q =>
      (measurable_pi_apply (shiftPort a q)).comp ((measurable_pi_apply (shiftPort a p)).comp
        ((measurable_pi_apply (x + a)).comp measurable_snd))

/-- For an invariant current law, mixing of cylinder events implies mixing
of all measurable events, through approximation in probability. -/
public theorem mixing_of_cylinder_mixing (P : Measure (TangledPair Site)) [IsProbabilityMeasure P]
    (hinv : ∀ a, P.map (shiftTangled a) = P)
    (h : ∀ E F, MeasurableSet E → MeasurableSet F → IsCurrentCylinder E → IsCurrentCylinder F →
      Tendsto (fun a : Site => P (E ∩ shiftTangled a ⁻¹' F)) cofinite (𝓝 (P E * P F))) :
    IsTangledMixing P := by
  refine ⟨fun a => ⟨measurable_shift_tangled a, hinv a⟩, fun E F hE hF => ?_⟩
  have ht : Tendsto (fun a : Site => P.real (E ∩ shiftTangled a ⁻¹' F)) cofinite
      (𝓝 (P.real E * P.real F)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨C, hC, hcyl, hCδ⟩ := approximate_cylinder P hE (show 0 < δ / 8 by positivity)
    obtain ⟨D, hD, hdyl, hDδ⟩ := approximate_cylinder P hF (show 0 < δ / 8 by positivity)
    have hc' := (ENNReal.tendsto_toReal (ENNReal.mul_ne_top (measure_ne_top P C) (measure_ne_top P D))).comp
      (h C D hC hD hcyl hdyl)
    have hcd : Tendsto (fun a : Site => P.real (C ∩ shiftTangled a ⁻¹' D)) cofinite
        (𝓝 (P.real C * P.real D)) := by
      change Tendsto (fun a : Site => P.real (C ∩ shiftTangled a ⁻¹' D)) cofinite
        (𝓝 ((P C * P D).toReal)) at hc'
      simpa only [measureReal_def, ENNReal.toReal_mul] using hc'
    filter_upwards [Metric.tendsto_nhds.mp hcd (δ / 4) (by positivity)] with a ha
    let x := P.real (E ∩ shiftTangled a ⁻¹' F)
    let y := P.real (C ∩ shiftTangled a ⁻¹' D)
    let z := P.real C * P.real D
    let w := P.real E * P.real F
    have hs : P.real ((shiftTangled a ⁻¹' D) ∆ (shiftTangled a ⁻¹' F)) = P.real (D ∆ F) := by
      rw [← Set.preimage_symmDiff, measureReal_def, measureReal_def, ← Measure.map_apply (measurable_shift_tangled a)
        (hD.symmDiff hF), hinv a]
    have hxy : |y - x| ≤ P.real (C ∆ E) + P.real (D ∆ F) := by
      simpa only [hs] using abs_inter_measures_sub P hC ((measurable_shift_tangled a) hD) hE ((measurable_shift_tangled a) hF)
    have hzw := abs_product_measures_sub P hC hD hE hF
    have he : x - w = (x - y) + (y - z) + (z - w) := by ring
    change dist x w < δ
    rw [Real.dist_eq, he]
    have hsum := (abs_add_le ((x - y) + (y - z)) (z - w)).trans
      (add_le_add (abs_add_le (x - y) (y - z)) le_rfl)
    rw [abs_sub_comm x y] at hsum
    rw [Real.dist_eq] at ha
    change |y - z| < δ / 4 at ha
    change |z - w| ≤ _ at hzw
    linarith only [hsum, ha, hxy, hzw, hCδ, hDδ, hδ]
  have hfinal := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
  change Tendsto (fun a => ENNReal.ofReal (P.real (E ∩ shiftTangled a ⁻¹' F))) cofinite
    (𝓝 (ENNReal.ofReal (P.real E * P.real F))) at hfinal
  simpa only [measureReal_def, ← ENNReal.toReal_mul,
    ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top P E) (measure_ne_top P F))] using hfinal

end Phi44.Proofs.GPPSLimit
