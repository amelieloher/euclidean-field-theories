module

public import KPZ.Statements.Sec09a.Information
import KPZ.Proofs.Foundations.Entropy.Variational
import KPZ.Proofs.Foundations.Information.Redraw

/-!
# Entropy bound for a crossing tested at sampled indices

For the redraw in Step 2 of the proof of Lemma 9.11, the past is retained in the
relative entropy comparison. The bad event itself uses only the indices
and the crossing noise.
-/

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace KPZ

/-- An event with a uniform exponential bound under redraw costs at most its
conditional mutual information plus `log 2` under the actual joint law. -/
public theorem forecastTwo_redraw_bad_event
    {Ω X A G : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] [mA : MeasurableSpace A] [mG : MeasurableSpace G]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {idx : Ω → X} {crossing : Ω → A} {past : Ω → G}
    (hi : Measurable idx) (ha : Measurable crossing) (hg : Measurable past)
    (hind : IndepFun past crossing μ)
    (hfin : condMutualInfo μ idx (mA.comap crossing) (mG.comap past) ≠ ⊤)
    (E : X → Set A) (hE : ∀ x, MeasurableSet (E x))
    {u : ℝ} (htail : ∀ x, (μ.map crossing) (E x) ≤ ENNReal.ofReal (Real.exp (-u))) :
    μ.real {ω | crossing ω ∈ E (idx ω)} * u ≤
      (condMutualInfo μ idx (mA.comap crossing) (mG.comap past)).toReal + Real.log 2 := by
  let ψ : Ω → (G × X) × A := fun ω => ((past ω, idx ω), crossing ω)
  let m := μ.map (fun ω => (past ω, idx ω))
  let p := μ.map crossing
  let μ' := μ.map ψ
  let ν := m.prod p
  let U : Set ((G × X) × A) := {q | q.2 ∈ E q.1.2}
  have hψ : Measurable ψ := (hg.prodMk hi).prodMk ha
  have : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff (hg.prodMk hi).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure μ' := (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).2 inferInstance
  have hU : MeasurableSet U := by
    have hrep : U = ⋃ x : X, {q | q.1.2 = x} ∩ Prod.snd ⁻¹' E x := by
      ext q
      simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h => ⟨q.1.2, rfl, h⟩, fun ⟨x, hx, h⟩ => hx ▸ h⟩
    rw [hrep]
    exact MeasurableSet.iUnion fun x => (measurable_fst.snd (measurableSet_singleton x)).inter
      (measurable_snd (hE x))
  have hEq : condMutualInfo μ idx (mA.comap crossing) (mG.comap past) = klDiv μ' ν :=
    condMutualInfoRedraw Ω μ X A G idx crossing past hi ha hg hind
  rw [hEq] at hfin ⊢
  have hactual : μ'.real U = μ.real {ω | crossing ω ∈ E (idx ω)} := by
    unfold Measure.real
    rw [Measure.map_apply hψ hU]
    rfl
  rw [← hactual]
  have hνU : ν U ≤ ENNReal.ofReal (Real.exp (-u)) := by
    rw [Measure.prod_apply hU]
    refine le_trans (lintegral_mono fun q => htail q.2) ?_
    rw [lintegral_const, measure_univ, mul_one]
  by_cases h0 : ν U = 0
  · have h_abs : μ' ≪ ν := (klDiv_ne_top_iff.mp hfin).1
    simp only [Measure.real, h_abs h0, ENNReal.toReal_zero, zero_mul]
    exact add_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))
  · have hp : 0 < ν.real U :=
      ENNReal.toReal_pos h0 (measure_ne_top _ _)
    have hlog := (entropyInequality ((G × X) × A) ν μ' hfin).2 U hU hp
    have hνexp : ν.real U ≤ Real.exp (-u) :=
      ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hνU
    have hule : u ≤ Real.log (1 / ν.real U) := by
      have hh := Real.log_le_log hp hνexp
      rw [Real.log_exp] at hh
      rw [one_div, Real.log_inv]
      linarith
    exact (mul_le_mul_of_nonneg_left hule ENNReal.toReal_nonneg).trans hlog

end KPZ
