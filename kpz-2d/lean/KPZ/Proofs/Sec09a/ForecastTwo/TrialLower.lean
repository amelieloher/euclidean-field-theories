module

public import KPZ.Proofs.Sec09a.ForecastTwo.PredictionEvent
import KPZ.Proofs.Sec09a.ForecastTwo.Covariance
public import KPZ.Proofs.Sec09a.ForecastTwo.Joins
public import KPZ.Proofs.Sec09a.ForecastTwo.MassTests
import KPZ.Proofs.Sec09a.ForecastTwo.TestStatistics
import KPZ.Proofs.Sec09a.ForecastTwo.Regions
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Sec09a.SampledInterval.Moments
import Mathlib.Probability.ConditionalExpectation

/-!
# The lower forecast covariance

A successful confined test at the chosen centre permits the four-cut
join in Step 3 of the proof of Lemma 9.11. The cost of the join is integrated using its
exponential tail. The comparison threshold may be capped from above at
an arbitrarily late quantile for the integrability of its maximum with
the whole height.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

private theorem exists_small_upper_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, P.real {ω | B < F ω} ≤ ε := by
  let A (n : ℕ) := {ω | (n : ℝ) < F ω}
  have hm (n : ℕ) : MeasurableSet (A n) := measurableSet_lt measurable_const hF
  have ha : Antitone A := fun i j h ω hw => (show (i : ℝ) ≤ j by exact_mod_cast h).trans_lt hw
  have he : (⋂ n, A n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun ω hw => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (F ω)
    exact (not_lt_of_ge hn.le) ((mem_iInter.mp hw) n)
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (hm n).nullMeasurableSet)
    ha ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  have H := ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨n, hn⟩ := H.exists
  refine ⟨n, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le).trans_eq (ENNReal.toReal_ofReal hε.le)

private theorem measurable_join_version {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v N k s : ℝ} (hd : 0 < d) (hv : 0 < v) (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hN : k + 3 * s + 2 ≤ N) :
    ∃ X : Ω → ℝ, Measurable X ∧ forecastTwo_logXi η d v ξ N k s =ᵐ[P] X := by
  let r := forecastTwo_join_times N k s
  have hspace (j : Fin 5) : r j.castSucc + 2 ≤ r j.succ := by
    fin_cases j
    · change 0 + 2 ≤ k
      linarith
    · change k + 2 ≤ k + s
      linarith
    · change k + s + 2 ≤ k + 2 * s
      linarith
    · change k + 2 * s + 2 ≤ k + 3 * s
      linarith
    · exact hN
  obtain ⟨f, hf, he, _⟩ := (cutsJoins_partIdentity η d v ⊤ hd hv le_top Ω P ξ hξ 4 (by decide)
    r hspace 0 0).1
  let F := twoEndedHeight η d v ξ 0 N 0 0
  have hF := (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise
    0 N (by linarith) ).2.1 0 0
  have hf' : Measurable f := hf.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl
  refine ⟨fun ω => F ω - Real.log (f ω).toReal,
    hF.sub (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hf')), ?_⟩
  filter_upwards [he] with ω hw
  exact congrArg (fun z => F ω - Real.log z.toReal) hw

/-- Integrating the large negative join error pays an exponentially small
term in the growth scale. -/
public theorem forecastTwo_join_error {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v N k s h C : ℝ} (hd : 0 < d) (hv : 0 < v)
    (hk : 2 ≤ k) (hs : 2 ≤ s) (hN : k + 3 * s + 2 ≤ N) (hh : 1 ≤ h) (hC : 0 ≤ C)
    (hTail : ∀ t : ℝ, 0 ≤ t → P {ω | t < |forecastTwo_logXi η d v ξ N k s ω|} ≤
      ENNReal.ofReal (C * Real.exp (-t / 4))) :
    let E (ω : Ω) := max (1 - 2 * h - forecastTwo_logXi η d v ξ N k s ω) 0
    Integrable E P ∧ (∫ ω, E ω ∂P) ≤ 4 * C * Real.exp (-h / 4) := by
  intro E
  obtain ⟨X, hX, he⟩ := measurable_join_version hξ hd hv hk hs hN (η := η)
  let Y (ω : Ω) := max (1 - 2 * h - X ω) 0
  have hY : Measurable Y := (measurable_const.sub hX).max measurable_const
  have heY : E =ᵐ[P] Y := he.fun_comp fun t => max (1 - 2 * h - t) 0
  have hT (t : ℝ) (ht : 0 ≤ t) : P {ω | t < Y ω} ≤
      ENNReal.ofReal ((C * Real.exp (-h / 4)) * Real.exp ((-(1 / 4) * t))) := by
    have H : {ω | t < E ω} =ᵐ[P] {ω | t < Y ω} := heY.fun_comp fun z => t < z
    rw [← measure_congr H]
    have hsub : {ω | t < E ω} ⊆ {ω | h + t < |forecastTwo_logXi η d v ξ N k s ω|} := by
      intro ω hw
      have hy : t < max (1 - 2 * h - forecastTwo_logXi η d v ξ N k s ω) 0 := hw
      have hy' := (lt_max_iff.mp hy).resolve_right (not_lt_of_ge ht)
      exact (show h + t < -forecastTwo_logXi η d v ξ N k s ω by linarith).trans_le (neg_le_abs _)
    refine (measure_mono hsub).trans ((hTail (h + t) (by linarith)).trans_eq ?_)
    rw [show -(h + t) / 4 = -h / 4 + (-(1 / 4) * t) by ring, Real.exp_add, mul_assoc]
  obtain ⟨hi, hI⟩ := SampledIntervalProof.integrable_of_exp_tail (μ := P) (C := C * Real.exp (-h / 4)) hY (fun _ => le_max_right _ _)
    (mul_nonneg hC (Real.exp_pos _).le) (by norm_num : (0 : ℝ) < 1 / 4) hT
  exact ⟨hi.congr heY.symm, (integral_congr_ae heY).trans_le (hI.trans_eq (by ring))⟩

/-- In a high disk test, the unconfined middle free height is at least the
test level, outside the common null set for deterministic lattice centres. -/
public theorem forecastTwo_disk_implies_free {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v a b : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hab : a + 2 ≤ b)
    (i : ℕ) (R L : ℝ) :
    ∀ᵐ ω ∂P, ∀ l : Fin 2 → ℤ, forecastTwo_diskTest η d v ξ a b (forecastTwo_center i l) R L ω = 1 →
      L ≤ freeHeight η d v ξ a b (forecastTwo_center i l) (forecastTwo_center i l) ω := by
  have H := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab).1
  filter_upwards [H] with ω hω l hl
  let x := forecastTwo_center i l
  let w := Real.log (heatKernel (b - a) 0)
  have htest : ENNReal.ofReal (Real.exp (L - w)) ≤ forecastTwo_diskMass η d v ξ a b x R ω := by
    by_contra hn
    change (if ENNReal.ofReal (Real.exp (L - w)) ≤ forecastTwo_diskMass η d v ξ a b x R ω then (1 : ℝ) else 0) = 1 at hl
    rw [ite_eq_right hn] at hl
    exact zero_ne_one hl
  have hmass : forecastTwo_diskMass η d v ξ a b x R ω ≤ twoEndedMass η d v ξ a b x x ω := by
    rw [forecastTwo_diskMass, twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hc := (htest.trans hmass).trans_eq (hω x x)
  have hlog := Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hc)
  rw [freeHeight, sub_self]
  exact sub_le_iff_le_add.mp hlog

/-- The selected middle test converts a correct forecast and a good prediction
into a positive pairing with the whole height. -/
public theorem forecastTwo_trial_at (hassoc : Association.partCond.Stmt)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v N k s n h L R C c : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hv : 0 < v)
    (hk : 2 ≤ k) (hs : 2 ≤ s) (hN : k + 3 * s + 2 ≤ N) (hh : 1 ≤ h) (hC : 0 ≤ C) (hc : 0 < c)
    (i M : ℕ) (hM : 0 < M) (hMR : 2 * R + 1 < (M : ℝ))
    {K : Ω → Finset (Fin 2 → ℤ)} (hK : Measurable[noiseSigma ξ (timeSlab 0 k)] K)
    (hcard : ∀ ω, ((K ω).card : ℝ) ≤ n)
    (hTail : ∀ t : ℝ, 0 ≤ t → P {ω | t < |forecastTwo_logXi η d v ξ N k s ω|} ≤
      ENNReal.ofReal (C * Real.exp (-t / 4)))
    (j : Ω → (Fin 2 → ℤ) × ℕ) (hj : Measurable[forecastTwo_exteriorSigma ξ k (k + 3 * s)] j)
    (pts : (Fin 2 → ℤ) × ℕ → Plane × Plane)
    (pred : Ω → ℝ) :
    let a := k + s
    let b := k + 2 * s
    let S := timeSlab (a + 1) (b - 1)
    let r := (2 : ℝ) ^ i
    let Z := freeHeight η d v ξ 0 N 0 0
    let γ := velocity η d v P ξ
    let μ := heightSampledLaw η d v P ξ N
    let Lmid := γ * s + (L + 3) * h
    Measurable[noiseSigma ξ Sᶜ] pred →
    (∀ᵐ ω ∂P, (j ω).1 ∈ K ω ∧
        let p := forecastTwo_center i (j ω).1
        let x := (pts (j ω)).1
        let y := (pts (j ω)).2
        pred ω = freeHeight η d v ξ 0 k 0 x ω + freeHeight η d v ξ (k + 3 * s) N y 0 ω +
          freeHeight η d v ξ k (k + s) x p ω + γ * s +
          freeHeight η d v ξ (k + 2 * s) (k + 3 * s) p y ω) →
    (∀ l : Fin 2 → ℤ, c ≤ P.real {ω | forecastTwo_diskTest η d v ξ a b
      (forecastTwo_center i l) (R * r) Lmid ω = 1}) →
    ∃ V : Ω → ℝ, Measurable[noiseSigma ξ (timeSlab 0 b)] V ∧ MemLp V 2 P ∧
      condExp (noiseSigma ξ (timeSlab 0 k)) P V =ᵐ[P] 0 ∧
      (∫ ω, V ω ^ 2 ∂P) ≤ (M : ℝ) ^ 2 * n ∧
      c * h * (μ.real {p | squareIndex (i : ℤ) (p.2 k) ∈ K p.1 ∧ Z p.1 ≤ pred p.1 + L * h}) ≤
        (∫ ω, Z ω * V ω ∂P) + 4 * C * Real.exp (-h / 4) := by
  intro a b S r Z γ μ Lmid hpred hselect hprob
  have hab : a + 2 ≤ b := by dsimp [a, b]; linarith
  have hN0 : (0 : ℝ) + 2 ≤ N := by linarith
  let m := noiseSigma ξ Sᶜ
  let : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  let 𝓗 := (⟨m, hm⟩ : {m : MeasurableSpace Ω // m ≤ mΩ})
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hind : Indep m (noiseSigma ξ S) P :=
    forecastTwo_indep_regions hξ.toIsWhiteNoise (by rw [compl_inter_self]; exact measure_empty)
  have hext : forecastTwo_exteriorSigma ξ k (k + 3 * s) ≤ m :=
    Foundations.Regional.noiseSigma_mono (compl_subset_compl.mpr (forecastTwo_middle_subset_crossing k s hs))
  have hjm : Measurable[m] j := hj.mono hext le_rfl
  have hKm : Measurable[m] K := hK.mono ((forecastTwo_past_le_exterior ξ k (k + 3 * s)).trans hext) le_rfl
  let g (l : Fin 2 → ℤ) := forecastTwo_diskTest η d v ξ a b (forecastTwo_center i l) (R * r) Lmid
  choose f hfm heq hf01 using fun l => forecastTwo_diskTest_local hξ (η := η)
    hd hv.le (show a < b by linarith) (forecastTwo_center i l) (R * r) Lmid
  have hfm' (l : Fin 2 → ℤ) : Measurable[noiseSigma ξ (forecastTwo_diskRegion a b i R d l)] (f l) := hfm l
  let β (l : Fin 2 → ℤ) := ∫ ω, f l ω ∂P
  let V (ω : Ω) := ∑ l ∈ K ω, (f l ω - β l)
  have hf (l : Fin 2 → ℤ) : Measurable (f l) :=
    (hfm l).mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl
  have hβ (l : Fin 2 → ℤ) : β l = P.real {ω | f l ω = 1} := by
    have H : f l = {ω | f l ω = 1}.indicator (1 : Ω → ℝ) := by
      funext ω
      rcases hf01 l ω with hw | hw <;> simp [hw]
    unfold β
    have Hset := measurableSet_eq_fun (hf l) (measurable_const (a := (1 : ℝ)))
    calc
      _ = ∫ ω, {ω | f l ω = 1}.indicator (1 : Ω → ℝ) ω ∂P := congrArg (fun g : Ω → ℝ => ∫ ω, g ω ∂P) H
      _ = _ := by
        rw [integral_indicator Hset]
        change (∫ _ω in {ω | f l ω = 1}, (1 : ℝ) ∂P) = _
        rw [setIntegral_const, smul_eq_mul, mul_one]
  have hβbounds (l : Fin 2 → ℤ) : c ≤ β l ∧ β l ≤ 1 := by
    rw [hβ l]
    refine ⟨?_, ?_⟩
    · have hEq : {ω | g l ω = 1} =ᵐ[P] {ω | f l ω = 1} := (heq l).fun_comp fun z => z = 1
      rw [Measure.real, ← measure_congr hEq]
      exact hprob l
    · simpa only [Measure.real, measure_univ, ENNReal.toReal_one] using
        (ENNReal.toReal_mono (measure_ne_top P univ) (measure_mono (subset_univ _)))
  obtain ⟨hVm, hV2, hV0, hVvar⟩ := forecastTwo_middle_statistics hξ.toIsWhiteNoise k a b
    (by linarith) (by dsimp [a]; linarith) (by linarith : a ≤ b) (i := i) (M := M) hM hd' hMR hK hcard f hfm' hf01
  refine ⟨V, hVm, hV2, hV0, hVvar, ?_⟩
  have hF := Foundations.twoEndedIntegrable η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise 0 N hN0 0 0
    2 (by norm_num)
  have hZ₂ : MemLp Z 2 P := hF.add (memLp_const _)
  have hZ : Integrable Z P := hZ₂.integrable one_le_two
  have hZm : Measurable Z :=
    ((Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise 0 N hN0).2.1 0 0).add_const _
  have hμ : μ.map Prod.fst = P := SampledIntervalProof.heightSampledLaw_map_fst hd hv.le
    hξ.toIsWhiteNoise (by linarith)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1
      (by rw [hμ]; infer_instance)
  have hβcond (l : Fin 2 → ℤ) : condExp m P (f l) =ᵐ[P] fun _ => β l := by
    have hh' : noiseSigma ξ (forecastTwo_diskRegion a b i R d l) ≤ noiseSigma ξ S :=
      Foundations.Regional.noiseSigma_mono fun p hp => ⟨hp.1.1, mem_univ _⟩
    exact condExp_indep_eq (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) hm
      (hfm' l).stronglyMeasurable ((Indep_iff _ _ _).mpr fun A B hA hB =>
        (Indep_iff _ _ _).mp hind.symm A B (hh' _ hA) hB)
  have hcond (l : Fin 2 → ℤ) : IsCondNondecreasingInNoise ξ S 𝓗 P (f l) := by
    obtain ⟨u, Φ, hsu, hm', he, hs'⟩ := forecastTwo_diskTest_cond hξ (η := η) hd hv.le
      (show a < b by linarith) (forecastTwo_center i l) (R * r) Lmid hS 𝓗 le_rfl hind
    exact ⟨u, Φ, hsu, hm', (heq l).symm.trans he, hs'⟩
  let T (ω : Ω) := pred ω + (L + 1) * h
  have hTm : Measurable[m] T := hpred.add_const _
  have hTm' : Measurable T := hTm.mono hm le_rfl
  let E (ω : Ω) := max (1 - 2 * h - forecastTwo_logXi η d v ξ N k s ω) 0
  obtain ⟨hEi, hE⟩ := forecastTwo_join_error hξ hd hv hk hs hN hh hC hTail (η := η)
  have hjoin := forecastTwo_join_lower hξ (η := η) hd hv hk hs hN
  have hmid := forecastTwo_disk_implies_free hξ.toIsWhiteNoise (η := η) hd hv.le hab i (R * r) Lmid
  have hpenalty : ∀ᵐ ω ∂P, f (j ω).1 ω * max (T ω - Z ω) 0 ≤ E ω := by
    filter_upwards [hjoin, hselect, hmid, ae_all_iff.mpr heq] with ω hjn hpr hmid' heq'
    rcases hf01 (j ω).1 ω with h0 | h1
    · simp only [h0, zero_mul, E, le_max_right]
    · rw [h1, one_mul]
      have htest := hmid' (j ω).1 (show g (j ω).1 ω = 1 from (heq' _).trans h1)
      have hs' := hjn (pts (j ω)).1 (forecastTwo_center i (j ω).1) (pts (j ω)).2
      have hp := hpr.2
      apply max_le_max_right
      change pred ω + (L + 1) * h - Z ω ≤ _
      dsimp only [Lmid] at htest
      change _ ≤ Z ω at hs'
      linarith only [htest, hs', hp]
  let Good := {p : Ω × Path | squareIndex (i : ℤ) (p.2 k) ∈ K p.1 ∧ Z p.1 ≤ pred p.1 + L * h}
  have hmain (ε : ℝ) (hε : 0 < ε) : c * h * μ.real Good ≤
        (∫ ω, Z ω * V ω ∂P) + 4 * C * Real.exp (-h / 4) + c * h * ε := by
    obtain ⟨U, hU⟩ := exists_small_upper_tail (P := P) hTm' hε
    let T' (ω : Ω) := min (T ω) U
    let D (ω : Ω) := max (T' ω - Z ω) 0
    have hT'm : Measurable[m] T' := hTm.min measurable_const
    have hDm : Measurable D := ((hT'm.mono hm le_rfl).sub hZm).max measurable_const
    have hDi : Integrable D P := by
      refine ((integrable_const |U|).add hZ.norm).mono' hDm.aestronglyMeasurable ?_
      apply ae_of_all
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (add_nonneg (abs_nonneg _) (norm_nonneg _))
      have ht' : T' ω ≤ U := min_le_right _ _
      change T' ω - Z ω ≤ |U| + ‖Z ω‖
      rw [Real.norm_eq_abs]
      linarith only [ht', le_abs_self U, neg_abs_le (Z ω)]
    have hmax : Integrable (fun ω => max (Z ω) (T' ω)) P :=
      (hZ.add hDi).congr (ae_of_all _ fun ω => by
        change Z ω + D ω = max (Z ω) (T' ω)
        dsimp only [D]
        rcases le_total (Z ω) (T' ω) with hl | hl
        · rw [max_eq_right hl, max_eq_left (sub_nonneg.mpr hl)]; ring
        · rw [max_eq_left hl, max_eq_right (sub_nonpos.mpr hl), add_zero])
    have hZmono : IsCondNondecreasingInNoise ξ S 𝓗 P Z :=
      forecastTwo_height_cond hξ hd hv.le hN0 0 0 hS 𝓗 le_rfl hind measurable_snd
        (fun _ _ _ hle => hle)
    have hmaxmono : IsCondNondecreasingInNoise ξ S 𝓗 P (fun ω => max (Z ω) (T' ω)) := by
      have htmeas : Measurable[m.prod inferInstance] (fun p : Ω × ℝ => max p.2 (T' p.1)) := by
        let : MeasurableSpace Ω := m
        exact measurable_snd.max (hT'm.comp measurable_fst)
      exact forecastTwo_height_cond hξ hd hv.le hN0 0 0 hS 𝓗 le_rfl hind (T := fun ω z => max z (T' ω)) htmeas
        (fun ω a b hle => max_le_max_right (T' ω) hle)
    have hcov := forecastTwo_covariance_lower hm hKm (hj := measurable_fst.comp hjm)
      (hmem := hselect.mono fun _ hw => hw.1) hZ hDi hf hf01 β hc.le hβbounds hcard
      (fun l _ hA => forecastTwo_assoc_centred hassoc hξ 𝓗 hind hZ hZmono (hf l) (hf01 l)
        (hcond l) (hβcond l) hA)
      (fun l _ hA => forecastTwo_assoc_centred hassoc hξ 𝓗 hind hmax hmaxmono (hf l) (hf01 l)
        (hcond l) (hβcond l) hA)
    have hpull (A : Set Ω) (hA : MeasurableSet A) : μ.real (Prod.fst ⁻¹' A) = P.real A := by
      unfold Measure.real
      rw [← Measure.map_apply measurable_fst hA, hμ]
    have hGood : μ.real Good ≤ P.real {ω | h ≤ D ω} + ε := by
      have hsub : Good ⊆ Prod.fst ⁻¹' {ω | h ≤ D ω} ∪ Prod.fst ⁻¹' {ω | U < T ω} := by
        intro p hp
        by_cases ht : T p.1 ≤ U
        · apply Or.inl
          have hd : Z p.1 ≤ pred p.1 + L * h := hp.2
          change h ≤ max (T' p.1 - Z p.1) 0
          apply (le_max_left _ _).trans'
          dsimp only [T', T]
          rw [min_eq_left ht]
          linarith only [hd]
        · exact Or.inr (lt_of_not_ge ht)
      refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans ?_
      refine (measureReal_union_le _ _).trans ?_
      rw [hpull _ (measurableSet_le measurable_const hDm),
        hpull _ (measurableSet_lt measurable_const hTm')]
      exact add_le_add_right hU _
    have hDmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => le_max_right _ _)
      hDi h
    have hcD : c * h * μ.real Good ≤ c * (∫ ω, D ω ∂P) + c * h * ε := by
      have H := mul_le_mul_of_nonneg_left hGood (show 0 ≤ c * h by positivity)
      rw [mul_add] at H
      have HH : c * h * P.real {ω | h ≤ D ω} ≤ c * ∫ ω, D ω ∂P := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hDmark hc.le
      exact H.trans (add_le_add_left HH _)
    have hselm : Measurable (fun ω => f (j ω).1 ω) :=
      (measurable_from_prod_countable_right (f := fun q : (Fin 2 → ℤ) × Ω => f q.1 q.2) hf).comp
        (((measurable_fst.comp hjm).mono hm le_rfl).prodMk measurable_id)
    have hpeni : Integrable (fun ω => D ω * f (j ω).1 ω) P := by
      refine hDi.norm.mono' (hDi.aestronglyMeasurable.mul hselm.aestronglyMeasurable) ?_
      exact ae_of_all _ fun ω => by
        rcases hf01 (j ω).1 ω with hz | ho
        · simp [hz]
        · simp [ho]
    have hEbound : ∫ ω, D ω * f (j ω).1 ω ∂P ≤ ∫ ω, E ω ∂P := by
      apply integral_mono_ae hpeni hEi
      filter_upwards [hpenalty] with ω hw
      rw [mul_comm]
      have hf0 : 0 ≤ f (j ω).1 ω := by rcases hf01 (j ω).1 ω with h | h <;> simp [h]
      exact (mul_le_mul_of_nonneg_left (max_le_max_right 0
        (sub_le_sub_right (min_le_left _ _) _)) hf0).trans hw
    change (∫ ω, D ω * (c - f (j ω).1 ω) ∂P) ≤ (∫ ω, Z ω * V ω ∂P) at hcov
    simp only [mul_sub] at hcov
    rw [integral_sub (hDi.mul_const c) hpeni, integral_mul_const, mul_comm _ c] at hcov
    linarith only [hcD, hcov, hEbound, hE]
  apply le_of_forall_pos_le_add
  intro ε hε
  have H := hmain (ε / (c * h)) (div_pos hε (by positivity))
  rwa [mul_div_cancel₀ _ (by positivity : 0 < c * h).ne'] at H

end KPZ
