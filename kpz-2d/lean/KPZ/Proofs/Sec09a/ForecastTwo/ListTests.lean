module

public import Mathlib.Probability.Moments.Variance
import KPZ.Proofs.Sec09a.ForecastTwo.Orthogonality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Centred tests on a random list

For Step 3 of the proof of Lemma 9.11, conditional first and paired moments pass to
the list by partitioning into its value events. Within each residue class
only orthogonal tests remain.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

private theorem list_partition {Ω J E : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω}
    {K : Ω → Finset J} (hK : Measurable K) {F : Ω → E} (hF : Integrable F μ) :
    HasSum (fun Q : Finset J => ∫ ω in K ⁻¹' {Q}, F ω ∂μ) (∫ ω, F ω ∂μ) := by
  let A (Q : Finset J) := K ⁻¹' {Q}
  have hm (Q : Finset J) : MeasurableSet (A Q) := hK (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint A) := fun _ _ h => (Set.disjoint_singleton.mpr h).preimage K
  have he : (⋃ Q, A Q) = univ := by
    ext ω
    simp only [A, mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    exact ⟨K ω, rfl⟩
  have H := hasSum_integral_iUnion hm hd hF.integrableOn
  rwa [he, setIntegral_univ] at H

/-- A random sum of bounded tests has bounded second moment given the
orthogonality of tests of the same colour on each list event. -/
public theorem forecastTwo_list_test_bounds {Ω J C : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] [Fintype C] [DecidableEq C]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {K : Ω → Finset J} (hK : Measurable[m] K) {n : ℝ}
    (hcard : ∀ ω, ((K ω).card : ℝ) ≤ n)
    {f : J → Ω → ℝ} (hf : ∀ j, Measurable[mΩ] (f j)) (hb : ∀ j ω, |f j ω| ≤ 1)
    (hcent : ∀ l A, MeasurableSet[m] A → (∫ ω in A, f l ω ∂P) = 0)
    (color : J → C) (horth : ∀ i j, i ≠ j → color i = color j →
      ∀ A, MeasurableSet[m] A → (∫ ω in A, f i ω * f j ω ∂P) = 0) :
    let V (ω : Ω) := ∑ j ∈ K ω, f j ω
    Measurable[mΩ] V ∧ MemLp V 2 P ∧ condExp m P V =ᵐ[P] 0 ∧
      (∫ ω, V ω ^ 2 ∂P) ≤ (Fintype.card C : ℝ) * n := by
  intro V
  let : MeasurableSpace Ω := mΩ
  have hKm : Measurable K := hK.mono hm le_rfl
  let F (q : Finset J × Ω) := ∑ j ∈ q.1, f j q.2
  have hFm : Measurable F := measurable_from_prod_countable_right
    (fun Q => Finset.measurable_sum Q (fun j _ => hf j))
  have hV : Measurable V := hFm.comp (hKm.prodMk measurable_id)
  have hvb (ω : Ω) : |V ω| ≤ n :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => hb j ω)).trans
      (by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hcard ω))
  have hf₂ (j : J) : MemLp (f j) 2 P :=
    MemLp.of_bound (hf j).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs] using hb j ω)
  have hV₂ : MemLp V 2 P := MemLp.of_bound hV.aestronglyMeasurable n (ae_of_all _ fun ω => by
    simpa only [Real.norm_eq_abs] using hvb ω)
  have hVi := hV₂.integrable one_le_two
  let A (Q : Finset J) := K ⁻¹' {Q}
  have hA (Q : Finset J) : MeasurableSet[m] (A Q) := hK (measurableSet_singleton _)
  have hAm (Q : Finset J) : MeasurableSet (A Q) := hm _ (hA Q)
  have hval (Q : Finset J) (ω : Ω) (h : ω ∈ A Q) : V ω = ∑ j ∈ Q, f j ω := by
    change K ω = Q at h
    dsimp only [V]
    rw [h]
  refine ⟨hV, hV₂, ?_, ?_⟩
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hVi (fun _ _ _ => integrable_zero _ _ _)
      (fun B hB _ => ?_) stronglyMeasurable_zero.aestronglyMeasurable
    have H := list_partition (μ := P.restrict B) hKm hVi.integrableOn
    have hz (Q : Finset J) : ∫ ω in A Q, V ω ∂P.restrict B = 0 := by
      rw [Measure.restrict_restrict (hAm Q)]
      rw [setIntegral_congr_fun ((hAm Q).inter (hm _ hB))
        (fun ω hw => hval Q ω hw.1)]
      rw [integral_finsetSum _ (fun j _ => ((hf₂ j).integrable one_le_two).integrableOn)]
      exact Finset.sum_eq_zero fun j _ => hcent j _ ((hA Q).inter hB)
    change HasSum (fun Q : Finset J => ∫ ω in A Q, V ω ∂P.restrict B) (∫ ω in B, V ω ∂P) at H
    simp only [hz] at H
    change (∫ _ω in B, (0 : ℝ) ∂P) = ∫ ω in B, V ω ∂P
    rw [integral_zero]
    exact (H.unique hasSum_zero).symm
  · have hsq : Integrable (fun ω => V ω ^ 2) P := by
      simp only [pow_two]
      exact hV₂.integrable_mul hV₂
    have hs (Q : Finset J) : ∫ ω in A Q, V ω ^ 2 ∂P ≤
        (Fintype.card C : ℝ) * n * P.real (A Q) := by
      obtain hnull | hpos := eq_or_ne (P (A Q)) 0
      · rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
        simp only [Measure.real, hnull, ENNReal.toReal_zero, mul_zero, le_refl]
      have hQ : (Q.card : ℝ) ≤ n := by
        obtain ⟨ω, hw⟩ := nonempty_of_measure_ne_zero hpos
        have hKQ : K ω = Q := hw
        simpa only [hKQ] using hcard ω
      rw [setIntegral_congr_fun (hAm Q) (fun ω hw => congrArg (fun x : ℝ => x ^ 2) (hval Q ω hw))]
      have H := forecastTwo_color_second (P := P.restrict (A Q)) (S := Q) color
        (fun j _ => (hf₂ j).mono_measure Measure.restrict_le_self)
        (fun i _ j _ hij hc => horth i j hij hc _ (hA Q))
      refine H.trans ?_
      calc
        _ ≤ (Fintype.card C : ℝ) * ∑ _j ∈ Q, P.real (A Q) := by
          gcongr with j hj
          have hg : (∫ _ω in A Q, (1 : ℝ) ∂P) = P.real (A Q) := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
          rw [← hg]
          apply integral_mono_of_nonneg
          · exact ae_of_all _ fun _ => sq_nonneg _
          · exact integrable_const 1
          · exact ae_of_all _ fun ω => by
              simpa only [sq_abs, one_pow, Pi.one_apply] using pow_le_pow_left₀ (abs_nonneg _) (hb j ω) 2
        _ = (Fintype.card C : ℝ) * (Q.card * P.real (A Q)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          rw [mul_assoc]
          gcongr
    have H := list_partition hKm hsq
    have hC := list_partition (μ := P) hKm
      (F := fun _ => (Fintype.card C : ℝ) * n) (integrable_const _)
    have hC' : HasSum (fun Q : Finset J => (Fintype.card C : ℝ) * n * P.real (A Q))
        ((Fintype.card C : ℝ) * n) := by
      have hfun (Q : Finset J) : (∫ _ω in K ⁻¹' {Q}, (Fintype.card C : ℝ) * n ∂P) =
          (Fintype.card C : ℝ) * n * P.real (A Q) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      simp_rw [hfun] at hC
      simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using hC
    rw [← H.tsum_eq, ← hC'.tsum_eq]
    exact Summable.tsum_le_tsum hs H.summable hC'.summable

end KPZ
