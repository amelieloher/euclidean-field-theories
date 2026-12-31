module

import KPZ.Proofs.Common.SquareIndex
public import KPZ.Statements.Sec09a.Forecast
public import KPZ.Statements.Sec09a.Sampled
public import KPZ.Statements.Sec09a.Concentration
public import KPZ.Statements.Sec09a.Signal
public import KPZ.Statements.Sec08.Association
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.ForecastTwo.Forward
import KPZ.Proofs.Sec09a.ForecastTwo.Reversal
import KPZ.Proofs.Sec09a.ForecastTwo.SizeLaw
import KPZ.Proofs.Sec09a.ForecastTwo.Selection
import KPZ.Proofs.Sec09a.ForecastTwo.Regions
import KPZ.Proofs.Sec09a.SampledInterval.Moments
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Lemma 9.11(ii), forecasts at a record scale

Forward forecasts are proved by testing
the middle third against the exterior prediction. Reversing the noise and
sampled path on the same space gives the future-measurable forecast lists.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

private theorem reverse_run {N a n : ℕ} (h : IsForecastRun N a n) :
    let a' := N - (a + n - 1)
    IsForecastRun N a' n ∧
      (Finset.Ico a (a + n)).image (fun k => N - k) = Finset.Ico a' (a' + n) ∧
      Set.InjOn (fun k : ℕ => N - k) ↑(Finset.Ico a (a + n)) := by
  classical
  intro a'
  rcases h with ⟨hN, hn, ha, hend⟩
  have hn0 : 0 < n := by omega
  have htop : a + n - 1 ≤ N := by omega
  have he : a' + a + n = N + 1 := by dsimp [a']; omega
  refine ⟨⟨hN, hn, by omega, by omega⟩, ?_, ?_⟩
  · ext k
    simp only [Finset.mem_image, Finset.mem_Ico]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, ⟨hj, hj'⟩, rfl⟩
      omega
    · intro hk
      exact ⟨N - k, by omega, by omega⟩
  · intro j hj k hk heq
    have hj' := Finset.mem_Ico.mp hj
    have hk' := Finset.mem_Ico.mp hk
    change N - j = N - k at heq
    omega

private theorem reversed_hit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ ζ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {d v : ℝ} {N : ℕ}
    (hm : Measurable (Prod.map (id : Ω → Ω) (forecastTwo_reversePath N)))
    (he : (heightSampledLaw η d v P ξ N).map (Prod.map id (forecastTwo_reversePath N)) =
      heightSampledLaw η d v P ζ N)
    (k i : ℕ) (hk : k ≤ N) (K : Ω → Finset (Fin 2 → ℤ)) (hK : Measurable K) :
    (heightSampledLaw η d v P ξ N).real {p | squareIndex (i : ℤ) (p.2 k) ∈ K p.1} =
    (heightSampledLaw η d v P ζ N).real {p | squareIndex (i : ℤ) (p.2 ((N - k : ℕ) : ℝ)) ∈ K p.1} := by
  let E : Set (Ω × Path) := {p | squareIndex (i : ℤ) (p.2 ((N - k : ℕ) : ℝ)) ∈ K p.1}
  have hE : MeasurableSet E := by
    let H (p : Ω × Path) := (squareIndex (i : ℤ) (p.2 ((N - k : ℕ) : ℝ)), K p.1)
    have hHm : Measurable H := (((KPZ.measurable_dyadic_squareIndex i).comp
      (ContinuousMap.measurable_eval _)).comp measurable_snd).prodMk (hK.comp measurable_fst)
    exact hHm (t := {q | q.1 ∈ q.2}) MeasurableSet.of_discrete
  have hpre : (Prod.map id (forecastTwo_reversePath N)) ⁻¹' E =
      {p | squareIndex (i : ℤ) (p.2 k) ∈ K p.1} := by
    ext p
    have H := forecastTwo_reversePath_apply
      (show 0 ≤ (↑(N - k) : ℝ) by positivity)
      (show (↑(N - k) : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.sub_le N k) p.2
    rw [Nat.cast_sub hk, sub_sub_cancel] at H
    change (squareIndex (i : ℤ) ((forecastTwo_reversePath N p.2) ((N - k : ℕ) : ℝ)) ∈ K p.1) ↔ _
    rw [Nat.cast_sub hk, H]
    rfl
  change _ = (heightSampledLaw η d v P ζ N).real E
  unfold Measure.real
  rw [← hpre, ← he, Measure.map_apply hm hE]

/-- Lemma 9.11(ii), using the named statements of its dependencies. -/
public theorem forecast_partII_of
    (h1 : SampledInterval.partII.Stmt) (h2 : PrescribedEnds.partII.Stmt)
    (h3 : BoxUpper.Stmt) (h4 : CutDefect.Stmt) (h5 : HighValueAtNewMax.Stmt)
    (h6 : Association.partCond.Stmt) (h7 : CutsJoins.partBounds.Stmt) (h12 : SampledPathTails.Stmt) : Forecast.partII.Stmt := by
  classical
  intro η Cw hCw ε hε δ hδ hδ'
  obtain ⟨C, T₀, hC, hforward⟩ :=
    forecastTwo_forward h1 h2 h3 h4 h5 h6 h7 h12 η hCw hε hδ hδ'
  refine ⟨C, T₀, hC, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N a n hrun s T i hNT hs hT hTs hmax him him' n' K _hnT hcard hmeas
  by_cases hn' : 1 ≤ n'
  swap
  · have hK (k : ℕ) (ω : Ω) : K k ω = ∅ := by
      by_contra hne
      have hh := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      exact hn' ((by exact_mod_cast hh : (1 : ℝ) ≤ ((K k ω).card : ℝ)).trans (hcard k ω))
    have hh : 1 ≤ hatGrowthSize η d v P ξ s :=
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (le_max_left _ _)
    simp only [hK, Finset.notMem_empty, Set.ofPred_false, measureReal_empty, runAverage,
      Finset.sum_const_zero, mul_zero]
    positivity
  rcases hmeas with hpast | hfuture
  · exact hforward Ω P ξ hξ d v hw N a n hrun s T i hNT hs hT hTs hmax him him'
      n' K hn' hcard hpast
  · let Q := Finset.Ico a (a + n)
    let a' := N - (a + n - 1)
    obtain ⟨hrun', hQ, hInj⟩ := reverse_run hrun
    have hkN (k : ℕ) (hk : k ∈ Q) : k ≤ N := by
      have := Finset.mem_Ico.mp hk
      have := hrun.2.2.2
      omega
    have hN0 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N from hrun.1.trans' (by norm_num))
    obtain ⟨ζ, hζ, hsigma, hmapm, hmap⟩ := forecastTwo_reverse_sample hξ (η := η)
      hw.d_pos hw.v_pos.le (show (0 : ℝ) < N by linarith)
    obtain ⟨hsizes, hvars⟩ := forecastTwo_same_sizes hξ.toIsWhiteNoise hζ.toIsWhiteNoise
      (η := η) hw.d_pos hw.v_pos.le
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
    have hsEq := hsizes s hs2
    have hmax' : IsRatioMax η d v P ζ δ s N := by
      refine ⟨hmax.1, hmax.2.1, fun l h4 hl => ?_⟩
      rw [← hsEq, ← hsizes l (by exact_mod_cast (show 2 ≤ l by omega))]
      exact hmax.2.2 l h4 hl
    have hrepl (k : ℕ) (hk : k ∈ Q) :
        ∃ K' : Ω → Finset (Fin 2 → ℤ), Measurable[noiseSigma ξ (timeSlab k N)] K' ∧
          (∀ ω, ((K' ω).card : ℝ) ≤ n') ∧ ∀ᵐ ω ∂P, K k ω ⊆ K' ω := by
      obtain ⟨K', hm, hb, he⟩ := forecastTwo_fill_list hn' (hfuture k hk) (hcard k)
      exact ⟨K', hm, fun ω => (hb ω).2, he⟩
    choose K' hK'm hK'card hK'ae using hrepl
    let R (k : ℕ) (ω : Ω) := if hk : N - k ∈ Q then K' (N - k) hk ω else ∅
    have hRcard (k : ℕ) (ω : Ω) : ((R k ω).card : ℝ) ≤ n' := by
      dsimp only [R]
      split
      · exact hK'card _ _ _
      · simpa only [Finset.card_empty, Nat.cast_zero] using hn'.trans' zero_le_one
    have hRm (k : ℕ) (hk : k ∈ Finset.Ico a' (a' + n)) :
        IsRandomFinsetIn P (noiseSigma ζ (timeSlab 0 k)) (R k) := by
      rw [← hQ] at hk
      obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp hk
      subst k
      have hjN := hkN j hj
      have he : N - (N - j) = j := by omega
      have H : N - (N - j) ∈ Q := he.symm ▸ hj
      have hRj : R (N - j) = K' j hj := by
        funext ω
        simp only [R, dite_eq_left H, he]
      rw [hRj]
      intro F
      refine ⟨{ω | K' j hj ω = F}, ?_, ae_eq_refl _⟩
      have hmeas' := (hK'm j hj).mono (hsigma (j : ℝ)) le_rfl
      rw [← Nat.cast_sub hjN] at hmeas'
      exact hmeas' (measurableSet_singleton F)
    have hbound := hforward Ω P ζ hζ d v hw N a' n hrun' s T i hNT hs hT hTs hmax'
      (hsEq ▸ him) (hsEq ▸ him') n' R hn' hRcard hRm
    rw [← hsEq, ← hvars N hN0] at hbound
    refine le_trans ?_ hbound
    unfold runAverage
    rw [← hQ, Finset.sum_image hInj]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro k hk
    have hk' := hkN k hk
    have hRk : R (N - k) = K' k hk := by
      have he : N - (N - k) = k := by omega
      have H : N - (N - k) ∈ Q := he.symm ▸ hk
      funext ω
      simp only [R, dite_eq_left H, he]
    rw [hRk, ← reversed_hit hmapm hmap k i hk' (K' k hk)
      ((hK'm k hk).mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl)]
    let μ := heightSampledLaw η d v P ξ N
    have hfst : μ.map Prod.fst = P := SampledIntervalProof.heightSampledLaw_map_fst hw.d_pos
      hw.v_pos.le hξ.toIsWhiteNoise hN0
    have : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1
        (by rw [hfst]; infer_instance)
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    have H := hK'ae k hk
    rw [← hfst] at H
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable H] with w hw hw'
    exact hw hw'

end KPZ
