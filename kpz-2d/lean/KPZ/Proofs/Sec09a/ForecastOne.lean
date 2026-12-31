module

public import KPZ.Statements.Sec09a.Forecast
public import KPZ.Statements.Sec09a.Signal
public import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Sec09a.ForecastOne.Forward
import KPZ.Proofs.Sec09a.ForecastOne.Reverse
import KPZ.Proofs.Sec09a.ForecastOne.Lists
import KPZ.Proofs.Sec09a.ForecastOne.Entropy

/-!
# Forecasts at unit scale

Lemma 9.11(i), with the reversal in Step 3 of the proof of Lemma 9.11.
The local test and rough height bounds are the two named inputs.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ
namespace ForecastOne

private theorem list_versions_on_run {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Finset ℕ} {n' : ℝ} (hn' : 0 ≤ n') {m : ℕ → MeasurableSpace Ω}
    {K : ℕ → Ω → Finset (Fin 2 → ℤ)} (hK : ∀ k ω, ((K k ω).card : ℝ) ≤ n')
    (hKm : ∀ k ∈ S, IsRandomFinsetIn P (m k) (K k)) :
    ∃ L : ℕ → Ω → Finset (Fin 2 → ℤ), (∀ k ∈ S, K k =ᵐ[P] L k) ∧
      (∀ k ∈ S, ∀ F, MeasurableSet[m k] {ω | L k ω = F}) ∧
      ∀ k ω, ((L k ω).card : ℝ) ≤ n' := by
  classical
  have he (k : ℕ) : ∃ L : Ω → Finset (Fin 2 → ℤ),
      (k ∈ S → K k =ᵐ[P] L ∧ ∀ F, MeasurableSet[m k] {ω | L ω = F}) ∧
      (∀ ω, ((L ω).card : ℝ) ≤ n') := by
    by_cases hk : k ∈ S
    · obtain ⟨L, hL, hm, hc⟩ := list_version hn' (hKm k hk) (hK k)
      exact ⟨L, fun _ => ⟨hL, hm⟩, hc⟩
    · exact ⟨fun _ => ∅, fun h => (hk h).elim, fun _ => by simpa using hn'⟩
  choose L hL hcard using he
  exact ⟨L, fun k hk => (hL k hk).1, fun k hk => (hL k hk).2, hcard⟩

private theorem listedEvent_real_congr {Ω : Type*} [MeasurableSpace Ω]
    {S : Measure (Ω × Path)} {P : Measure Ω} (hfst : MeasurePreserving Prod.fst S P)
    {K L : Ω → Finset (Fin 2 → ℤ)} (he : K =ᵐ[P] L) (k : ℝ) :
    S.real (listedEvent k K) = S.real (listedEvent k L) := by
  apply measureReal_congr
  have h : ∀ᵐ ω ∂S.map Prod.fst, K ω = L ω := by rw [hfst.map_eq]; exact he
  have h' : ∀ᵐ p ∂S, K p.1 = L p.1 := ae_of_ae_map hfst.aemeasurable h
  filter_upwards [h'] with p hp
  simp only [listedEvent, Set.mem_ofPred_eq, hp]

private theorem reverse_run {N a n : ℕ} (h : IsForecastRun N a n) :
    IsForecastRun N (N + 1 - (a + n)) n := by
  obtain ⟨hN, hn, ha, hend⟩ := h
  refine ⟨hN, hn, ?_, ?_⟩ <;> omega

private theorem reverse_index_mem {N a n k : ℕ} (h : IsForecastRun N a n)
    (hk : k ∈ Finset.Ico (N + 1 - (a + n)) (N + 1 - (a + n) + n)) :
    N - k ∈ Finset.Ico a (a + n) := by
  obtain ⟨hN, hn, ha, hend⟩ := h
  obtain ⟨hl, hh⟩ := Finset.mem_Ico.1 hk
  exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

private theorem reverse_run_average {N a n : ℕ} (hr : IsForecastRun N a n) (p : ℕ → ℝ) :
    runAverage (N + 1 - (a + n)) n (fun k => p (N - k)) = runAverage a n p := by
  unfold runAverage
  congr 1
  refine Finset.sum_bij (fun k _ => N - k) (fun k hk => reverse_index_mem hr hk) ?_ ?_ ?_
  · intro i hi j hj hij
    obtain ⟨_, hiN⟩ := run_bounds (reverse_run hr) hi
    obtain ⟨_, hjN⟩ := run_bounds (reverse_run hr) hj
    have hi' : i ≤ N := by
      have hh : (i : ℝ) ≤ N := by linarith
      exact_mod_cast hh
    have hj' : j ≤ N := by
      have hh : (j : ℝ) ≤ N := by linarith
      exact_mod_cast hh
    omega
  · intro j hj
    refine ⟨N - j, ?_, ?_⟩
    · obtain ⟨hl, hh⟩ := Finset.mem_Ico.1 hj
      obtain ⟨hN, hn, ha, hend⟩ := hr
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    · obtain ⟨hl, hh⟩ := Finset.mem_Ico.1 hj
      obtain ⟨hN, hn, ha, hend⟩ := hr
      omega
  · intro k hk
    rfl

end ForecastOne

open ForecastOne in
public theorem forecast_partI_of (h1 : LocalTest.Stmt) (h2 : RoughBounds.Stmt) :
    Forecast.partI.Stmt := by
  intro η Cw hCw ε hε
  obtain ⟨C, hC, hForward⟩ := forward_of h1 h2 η Cw hCw ε hε
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ ξ hξ d v hw N a n hr n' K hK hnoise
  let Pstar := heightSampledLaw η d v P ξ N
  let F := twoEndedHeight η d v ξ 0 N 0 0
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N from le_trans (by decide) hr.1)
  have hfst : MeasurePreserving Prod.fst Pstar P :=
    heightSampled_fst hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise hN
  obtain ⟨ω, _⟩ := nonempty_of_measure_ne_zero (show P Set.univ ≠ 0 by simp)
  have hn' : 0 ≤ n' := (Nat.cast_nonneg (K 0 ω).card).trans (hK 0 ω)
  change runAverage a n (fun k => Pstar.real (listedEvent k (K k))) ≤
    ε + C * Real.sqrt (variance F P) * Real.sqrt (n' / n)
  rcases hnoise with hKpast | hKfuture
  · obtain ⟨L, hKL, hLm, hLc⟩ := list_versions_on_run hn' hK hKpast
    have he : runAverage a n (fun k => Pstar.real (listedEvent k (K k))) =
        runAverage a n (fun k => Pstar.real (listedEvent k (L k))) := by
      unfold runAverage
      congr 1
      exact Finset.sum_congr rfl fun k hk => listedEvent_real_congr hfst (hKL k hk) k
    rw [he]
    exact hForward Ω P ξ hξ d v hw N a n hr n' L hLc hLm
  · obtain ⟨L, hKL, hLm, hLc⟩ := list_versions_on_run hn' hK hKfuture
    have he : runAverage a n (fun k => Pstar.real (listedEvent k (K k))) =
        runAverage a n (fun k => Pstar.real (listedEvent k (L k))) := by
      unfold runAverage
      congr 1
      exact Finset.sum_congr rfl fun k hk => listedEvent_real_congr hfst (hKL k hk) k
    rw [he]
    obtain ⟨ξ', T, hξ', hT, hTeval, hσ, hP, hvar⟩ :=
      reverse_law hξ η hw.d_pos hw.v_pos.le hN
    let a' := N + 1 - (a + n)
    let L' (k : ℕ) := L (N - k)
    have hr' : IsForecastRun N a' n := reverse_run hr
    have hσ' (k : ℕ) (hk : k ∈ Finset.Ico a' (a' + n)) :
        ∀ A, MeasurableSet[noiseSigma ξ' (timeSlab 0 k)] {ω | L' k ω = A} := by
      obtain ⟨_, hh⟩ := run_bounds hr' hk
      have hkn : k ≤ N := by
        have hle : (k : ℝ) ≤ N := by linarith
        exact_mod_cast hle
      intro A
      have hm := hLm (N - k) (reverse_index_mem hr hk) A
      apply hσ k
      rwa [← Nat.cast_sub hkn]
    have hbound := hForward Ω P ξ' hξ' d v hw N a' n hr' n' L'
      (fun k => hLc (N - k)) hσ'
    have hreal (k : ℕ) (hk : k ∈ Finset.Ico a' (a' + n)) :
        (heightSampledLaw η d v P ξ' N).real (listedEvent k (L' k)) =
          Pstar.real (listedEvent (N - k : ℕ) (L (N - k))) := by
      obtain ⟨hlo, hhi⟩ := run_bounds hr' hk
      have hkn : k ≤ N := by
        have hle : (k : ℝ) ≤ N := by linarith
        exact_mod_cast hle
      have hm : MeasurableSet (listedEvent k (L' k)) :=
        measurable_listedEvent (fun A => (Foundations.Regional.noiseSigma_le hξ'.toIsWhiteNoise)
          _ (hσ' k hk A))
      have hset : (Prod.map id T) ⁻¹' listedEvent k (L' k) =
          listedEvent (N - k : ℕ) (L (N - k)) := by
        ext p
        simp only [Set.mem_preimage, listedEvent, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd,
          id_eq, hTeval _ _ ((by norm_num : (0 : ℝ) ≤ 1).trans hlo) (by linarith : (k : ℝ) ≤ N),
          Nat.cast_sub hkn, L']
      rw [hP, measureReal_def, measureReal_def, Measure.map_apply (measurable_id.prodMap hT) hm, hset]
    have htransport : runAverage a' n (fun k => (heightSampledLaw η d v P ξ' N).real
        (listedEvent k (L' k))) = runAverage a n (fun k => Pstar.real (listedEvent k (L k))) := by
      refine Eq.trans ?_ (reverse_run_average hr _)
      unfold runAverage
      congr 1
      exact Finset.sum_congr rfl hreal
    rw [htransport, hvar] at hbound
    exact hbound

end KPZ
