module

public import KPZ.Statements.Foundations.TorusMeasures
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Sec05.Comparison.Measure
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Marginals of the stationary maximiser sample at Section 6.3 (Steps 1 and 4 of the proof
of Lemma 6.6). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

private theorem product_sample_marginal {E : Type} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] {m n : ℕ} (e : Fin m ↪ Fin n) :
    (Measure.pi (fun _ : Fin n => P)).map (fun X => X ∘ e) = Measure.pi (fun _ : Fin m => P) := by
  classical
  have he : Measurable (fun X : Fin n → E => X ∘ e) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  refine (Measure.pi_eq (fun S hS => ?_)).symm
  let R (j : Fin n) : Set E := if hj : ∃ i, e i = j then S (Classical.choose hj) else univ
  have hR (i : Fin m) : R (e i) = S i := by
    let hi : ∃ k, e k = e i := ⟨i, rfl⟩
    change (if hj : ∃ k, e k = e i then S (Classical.choose hj) else univ) = _
    rw [dite_eq_left hi, e.injective (Classical.choose_spec hi)]
  have he' : (fun X : Fin n → E => X ∘ e) ⁻¹' univ.pi S = univ.pi R := by
    ext X
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j
      by_cases hj : ∃ i, e i = j
      · rw [← Classical.choose_spec hj, hR]
        exact h _
      · simp only [R, dite_eq_right hj, mem_univ]
    · intro h i
      exact hR i ▸ h (e i)
  rw [Measure.map_apply he (MeasurableSet.univ_pi hS), he', Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e))
    (f := fun j => P (R j))]
  · rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => congrArg P (hR i)
  · intro j _ hj
    have hj' : ¬∃ i, e i = j := by
      simpa only [Finset.mem_map, Finset.mem_univ, true_and] using hj
    simp only [R, dite_eq_right hj', measure_univ]

private theorem stationary_integrate_toSignedMeasure {E : Type} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (f : E → ℝ) :
    integrateSigned μ.toSignedMeasure f = ∫ x, f x ∂μ := by
  have hmul : ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact mul_comm _ _
  unfold integrateSigned
  rw [hmul]
  exact VectorMeasure.integral_toSignedMeasure

public theorem stationarySampleMarginals : StationarySampleMarginals.Stmt := by
  intro η d v l _ _ _ hl hlt μ hμ s hs
  let _ : IsProbabilityMeasure μ := hμ.1
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨κ, hκ, hκeq⟩ := maximiserMeasurable.2.2.2 s hs l hl₀ hlt 0
  let _ : IsMarkovKernel κ := hκ
  let K (n : ℕ) : Kernel Height (Fin n → Plane) :=
    ⟨fun h => Measure.pi (fun _ => κ h), Comparison.measurable_probability_pi κ n⟩
  let _ (n : ℕ) : IsMarkovKernel (K n) :=
    ⟨fun h => inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => κ h)))⟩
  let M (n : ℕ) : Measure (Fin n → Plane) := (K n ∘ₘ μ).map (projectPositions l)
  let _ (n : ℕ) : IsProbabilityMeasure (M n) :=
    (Measure.isProbabilityMeasure_map_iff (torusPositionProjection_measurable l n).aemeasurable).2
      inferInstance
  let A (n : ℕ) : PositionMeasures n := (M n).toSignedMeasure
  have hMarg (m n : ℕ) (e : Fin m ↪ Fin n) :
      (A n).map (fun X => X ∘ e) = A m := by
    have he : Measurable (fun X : Fin n → Plane => X ∘ e) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
    have hmap : (K n).map (fun X => X ∘ e) = K m := by
      ext h : 1
      rw [Kernel.map_apply _ he]
      exact product_sample_marginal (κ h) e
    have hM : (M n).map (fun X => X ∘ e) = M m := by
      dsimp only [M]
      rw [Measure.map_map he (torusPositionProjection_measurable l n)]
      change (K n ∘ₘ μ).map (projectPositions l ∘ fun X => X ∘ e) = _
      rw [← Measure.map_map (torusPositionProjection_measurable l m) he,
        Measure.map_comp μ (K n) he, hmap]
    ext U hU
    simp only [A, VectorMeasure.map_apply _ he hU, Measure.toSignedMeasure_apply_measurable
      (he hU), Measure.toSignedMeasure_apply_measurable hU, measureReal_def]
    rw [← Measure.map_apply he hU, hM]
  refine ⟨A, fun n => ⟨⟨?_, ?_⟩, fun σ => hMarg n n σ.toEmbedding, ?_, ?_⟩, hMarg⟩
  · have hπ := torusPositionProjection_measurable l n
    have hid := torusPositionProjection_idempotent (ENNReal.toReal_pos hl₀.ne' hlt.ne).ne'
      (n := n)
    ext U hU
    simp only [A, VectorMeasure.map_apply _ hπ hU, Measure.toSignedMeasure_apply_measurable
      (hπ hU), Measure.toSignedMeasure_apply_measurable hU, measureReal_def, M,
      Measure.map_apply hπ (hπ hU), Measure.map_apply hπ hU]
    have hp : projectPositions l ⁻¹' (projectPositions l ⁻¹' U) = projectPositions l ⁻¹' U :=
      Set.ext fun X => by simp only [mem_preimage, hid]
    rw [hp]
  · intro f hf hp hb
    let g : Height × (Fin n → Plane) → ℝ := f ∘ Prod.snd
    have hg : Measurable g := hf.comp measurable_snd
    have hi : Integrable g (μ ⊗ₘ K n) :=
      Integrable.of_bound hg.aestronglyMeasurable 1
        (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb z.2))
    unfold A
    rw [stationary_integrate_toSignedMeasure]
    dsimp only [M]
    rw [
      integral_map (torusPositionProjection_measurable l n).aemeasurable hf.aestronglyMeasurable]
    change (∫ X, (f ∘ projectPositions l) X ∂(K n ∘ₘ μ)) = _
    rw [periodic_comp_torusPositionProjection hp, ← Measure.snd_compProd]
    change (∫ X, f X ∂(μ ⊗ₘ K n).map Prod.snd) = _
    rw [integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
    change (∫ x, g x ∂(μ ⊗ₘ K n)) = _
    rw [Measure.integral_compProd hi]
    apply integral_congr_ae
    filter_upwards [hμ.2.1] with h hh
    change (∫ X, f X ∂Measure.pi (fun _ : Fin n => κ h)) = _
    rw [hκeq h hh.1]
  · dsimp only [A]
    rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, probReal_univ]
  · intro U
    by_cases hU : MeasurableSet U
    · dsimp only [A]
      rw [Measure.toSignedMeasure_apply_measurable hU]
      exact measureReal_nonneg
    · rw [VectorMeasure.not_measurable _ hU]

end KPZ.Foundations
