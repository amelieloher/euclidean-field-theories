module

public import KPZ.Statements.Sec09a.Forecast
public import KPZ.Statements.Sec09a.Concentration
public import KPZ.Statements.Sec09a.Sampled
public import KPZ.Statements.Sec08.Association
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.ForecastTwo.Scales
import KPZ.Proofs.Sec09a.ForecastTwo.Crossing
import KPZ.Proofs.Sec09a.ForecastTwo.Selection
import KPZ.Proofs.Sec09a.ForecastTwo.PredictionEvent
import KPZ.Proofs.Sec09a.ForecastTwo.Temporal
import KPZ.Proofs.Sec09a.ForecastTwo.TrialLower
import KPZ.Proofs.Sec09a.ForecastTwo.Joins
import KPZ.Proofs.Sec09a.ForecastTwo.Confined
import KPZ.Proofs.Sec09a.ForecastTwo.MassTests
import KPZ.Proofs.Sec09a.ForecastTwo.Bounds
import KPZ.Proofs.Sec09a.Box.Slabs
import KPZ.Proofs.Sec09a.SampledInterval.Average
import KPZ.Proofs.Sec09a.SampledInterval.Moments
import KPZ.Proofs.Sec09a.SampledInterval.Height
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import KPZ.Proofs.Common.GaussianKernels

/-!
# Forward forecasts at a record scale

Steps 2 and 3 of the proof of Lemma 9.11.
The crossing tail, predictor, and test covariance are combined
with constants chosen before the probability space and the run.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

private theorem runAverage_le {a n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ k ∈ Finset.Ico a (a + n), f k ≤ g k) :
    runAverage a n f ≤ runAverage a n g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

private theorem runAverage_const' {a n : ℕ} (hn : 0 < n) (x : ℝ) :
    runAverage a n (fun _ => x) = x := by
  rw [runAverage, SampledIntervalProof.sum_run_const, inv_mul_cancel_left₀ (by exact_mod_cast hn.ne')]

private theorem runAverage_add' (a n : ℕ) (f g : ℕ → ℝ) :
    runAverage a n (fun k => f k + g k) = runAverage a n f + runAverage a n g := by
  simp only [runAverage, Finset.sum_add_distrib, mul_add]

private theorem runAverage_mul' (a n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    runAverage a n (fun k => x * f k) = x * runAverage a n f := by
  simp only [runAverage, ← Finset.mul_sum]
  ring

private theorem eventually_root_bound {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    ∃ B : ℝ, ∀ x : ℝ, B ≤ x → L ≤ (x / 4) ^ δ := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hδ).eventually_ge_atTop L)
  exact ⟨4 * B, fun x hx => hB (x / 4) (by linarith)⟩

private theorem choose_disk_radius {C c p : ℝ} (hC : 0 < C) (hc : 0 < c) (hp : 0 < p) :
    ∃ R : ℝ, 0 ≤ R ∧ C * Real.exp (-(c * R ^ 2)) ≤ p := by
  let R := Real.sqrt (C / (c * p))
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hr' : R ^ 2 = C / (c * p) := Real.sq_sqrt (by positivity)
  have he := Real.add_one_le_exp (c * R ^ 2)
  have hcp : p * (c * R ^ 2) = C := by
    rw [hr']
    field_simp
  have H : C ≤ p * Real.exp (c * R ^ 2) :=
    hcp ▸ (mul_le_mul_of_nonneg_left (show c * R ^ 2 ≤ Real.exp (c * R ^ 2) by linarith) hp.le)
  refine ⟨R, hr, ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr H

/-- Forecast with a past-measurable list. Time reversal supplies the other
orientation in the fixed statement. -/
public theorem forecastTwo_forward
    (hsampled : SampledInterval.partII.Stmt) (hprescribed : PrescribedEnds.partII.Stmt)
    (hbox : BoxUpper.Stmt) (hcut : CutDefect.Stmt) (hhigh : HighValueAtNewMax.Stmt)
    (hassoc : Association.partCond.Stmt) (hjoin : CutsJoins.partBounds.Stmt)
    (hpaths : SampledPathTails.Stmt) (η : Mollifier) {Cw ε δ : ℝ}
    (hCw : 1 ≤ Cw) (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1 / 100) :
    ∃ C T₀ : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    ∀ N a n : ℕ, IsForecastRun N a n →
    ∀ s T i : ℕ, N = s * T → 4 ≤ s → T₀ ≤ T → T ≤ s → IsRatioMax η d v P ξ δ s N →
      (4 : ℝ) ^ i ≤ s * hatGrowthSize η d v P ξ s →
      s * hatGrowthSize η d v P ξ s < (4 : ℝ) ^ (i + 1) →
    ∀ (n' : ℝ) (K : ℕ → Ω → Finset (Fin 2 → ℤ)), 1 ≤ n' →
      (∀ k ω, ((K k ω).card : ℝ) ≤ n') →
      (∀ k ∈ Finset.Ico a (a + n), IsRandomFinsetIn P (noiseSigma ξ (timeSlab 0 k)) (K k)) →
    runAverage a n (fun k => (heightSampledLaw η d v P ξ N).real
      {p | squareIndex i (p.2 k) ∈ K k p.1}) ≤
      ε + C * Real.sqrt (variance (twoEndedHeight η d v ξ 0 N 0 0) P) /
        hatGrowthSize η d v P ξ s * Real.sqrt (n' / T) := by
  let q := min ε 1 / 8
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hqε : 8 * q ≤ ε := by dsimp [q]; linarith [min_le_left ε (1 : ℝ)]
  obtain ⟨Cdcut, hCdcut, hpred⟩ := forecastTwo_prediction_at hcut η hCw
  let α := min (q / (Cdcut + 1)) (1 / 2)
  have hα : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨B₀, Cd, Ci, hB₀, hCd, hCi, hcross⟩ :=
    forecastTwo_crossing hsampled hprescribed η hCw hδ hδ' hα hα1
  obtain ⟨z, hz, htail⟩ := forecastTwo_crossing_tail hbox η hCw (C₀ := 4) (by norm_num) hCi.le hq
  let D := 1 + Real.sqrt (Cd / q)
  let u := Real.sqrt (2 / q)
  have hD : 1 < D := by dsimp [D]; exact lt_add_of_pos_right _ (by positivity)
  have hu : 0 < u := by dsimp [u]; positivity
  have huq : 2 / u ^ 2 = q := by
    dsimp [u]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  let L := z + 2 + 2 * (2 + u + D ^ 2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨p, s₀, hp, hhigh'⟩ := hhigh η Cw hCw δ hδ hδ' (L + 5) (by positivity)
  obtain ⟨Cx, hc, hCx, hc', hdisk⟩ := forecastTwo_disk_high hpaths
  obtain ⟨R, hR, hRtail⟩ := choose_disk_radius hCx hc' (show 0 < p / 2 by positivity)
  let M := ⌊2 * R + 1⌋₊ + 1
  have hM : 0 < M := Nat.succ_pos _
  have hMR : 2 * R + 1 < (M : ℝ) := by
    dsimp [M]
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  obtain ⟨Cj, hCj, hj⟩ := forecastTwo_join_tail hjoin η hCw
  obtain ⟨B₁, hB₁⟩ := eventually_root_bound hδ
    (max (2 * Real.log (2 * Real.pi)) (max (Real.log 2) (4 * Cj / (p / 2 * q))))
  let T₀ := max B₀ (max s₀ B₁)
  let C := 4 * (M : ℝ) / (p / 2)
  refine ⟨C, T₀, by dsimp [C]; positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N a n hrun s T i hNT hs hT hTs hmax him him' n' K hn' hcard hK
  let μ := heightSampledLaw η d v P ξ N
  let h := hatGrowthSize η d v P ξ s
  let Z := freeHeight η d v ξ 0 N 0 0
  let r := (2 : ℝ) ^ i
  have hB₀T : B₀ ≤ (T : ℝ) := (le_max_left _ _).trans hT
  have ht48 : 48 ≤ T := by exact_mod_cast hB₀.trans hB₀T
  have hts : (T : ℝ) ≤ s := by exact_mod_cast hTs
  have hs₀ : s₀ ≤ (s : ℝ) := ((le_max_left s₀ B₁).trans (le_max_right B₀ _)).trans (hT.trans hts)
  have hB₁s : B₁ ≤ (s : ℝ) := ((le_max_right s₀ B₁).trans (le_max_right B₀ _)).trans (hT.trans hts)
  have hh : 1 ≤ h := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (le_max_left _ _)
  have hhbig := (hB₁ s hB₁s).trans (forecastTwo_record_lower hmax)
  have hLπ := (le_max_left _ _).trans hhbig
  have hL2 := ((le_max_left _ _).trans (le_max_right (2 * Real.log (2 * Real.pi)) _)).trans hhbig
  have hjh := ((le_max_right (Real.log 2) _).trans
    (le_max_right (2 * Real.log (2 * Real.pi)) _)).trans hhbig
  have hN0 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N from hrun.1.trans' (by norm_num))
  have hfst : μ.map Prod.fst = P := SampledIntervalProof.heightSampledLaw_map_fst hw.d_pos hw.v_pos.le
    hξ.toIsWhiteNoise hN0
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1
      (by rw [hfst]; infer_instance)
  have hn : 0 < n := by have := hrun.1; have := hrun.2.1; omega
  have h48 : 48 * s ≤ N := by rw [hNT, mul_comm 48]; exact Nat.mul_le_mul_left s ht48
  have hnN : N ≤ 8 * n := hrun.2.1
  have hcuts (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) : 2 ≤ k ∧ k + 3 * s + 2 ≤ N := by
    have := hrun.1
    have := hrun.2.2.1
    have := hrun.2.2.2
    rw [Finset.mem_Ico] at hk
    omega
  have h3sN : 3 * s ≤ N := by omega
  obtain ⟨hdispI, hdisp, hinfo, _, hlogN⟩ :=
    hcross P ξ hξ d v hw N a n s T i hrun hNT hB₀T hTs hmax him'
  have hlogNh : Real.log N ≤ h / 2 := by
    refine hlogN.trans ((mul_le_mul_of_nonneg_right (min_le_right (q / (Cdcut + 1)) (1 / 2))
      (show 0 ≤ h by linarith)).trans_eq (by ring))
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hlog3s : Real.log ((3 : ℝ) * s) ≤ h / 2 :=
    (Real.log_le_log (by positivity) (by exact_mod_cast h3sN)).trans hlogNh
  have hlogs : Real.log (2 * Real.pi * s) ≤ h := by
    rw [Real.log_mul (by positivity) hs0.ne']
    have H := (Real.log_le_log hs0 (by exact_mod_cast (show s ≤ N by omega))).trans hlogNh
    linarith only [H, hLπ]
  have hsize3 : hatGrowthSize η d v P ξ (3 * s) + Real.log (3 * s) ≤ 4 * h := by
    have H := forecastTwo_record_upper hmax (j := 3 * s) (by omega) (by exact_mod_cast h3sN)
    have hdiv : ((↑(3 * s) : ℝ) / s) = 3 := by push_cast; field_simp
    rw [hdiv] at H
    push_cast at H
    have hpow : (3 : ℝ) ^ δ ≤ 3 := Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
    linarith only [H.trans (mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ h)), hlog3s, hh]
  have hcrossTail := htail Ω P ξ hξ d v hw N a n (3 * s) i (by omega) hn
    (by omega) h hh (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsize3)
    (him.trans (by push_cast; nlinarith only [mul_nonneg hs0.le (show 0 ≤ h by linarith)])) hinfo
  have hr2 : r ^ 2 = (4 : ℝ) ^ i := by
    dsimp [r]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hdistTail :
      runAverage a n (fun k => μ.real {p | (D - 1) * r <
        ‖p.2 ((k + 3 * s : ℕ) : ℝ) - p.2 k‖}) ≤ q := by
    let B := ((D - 1) * r) ^ 2
    have hB : 0 < B := sq_pos_of_pos (mul_pos (sub_pos.mpr hD) hr0)
    have hBq : q * B = Cd * (4 : ℝ) ^ i := by
      dsimp [B, D]
      rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt (by positivity), hr2]
      field_simp
    have H := forecastTwo_average_markov (P := μ) hdispI
      (fun _ _ => ae_of_all _ fun _ => sq_nonneg _) hB hdisp
    have he (k : ℕ) : {p : Ω × Path | B < ‖p.2 ((k + 3 * s : ℕ) : ℝ) - p.2 k‖ ^ 2} =
        {p | (D - 1) * r < ‖p.2 ((k + 3 * s : ℕ) : ℝ) - p.2 k‖} := by
      ext p
      simp only [B, mem_ofPred_eq]
      exact pow_lt_pow_iff_left₀ (mul_nonneg (by linarith) hr0.le) (norm_nonneg _) (by decide)
    simp_rw [he] at H
    rw [← hBq, mul_div_cancel_right₀ _ hB.ne'] at H
    exact H
  have hgrowth : IsRatioMax η d v P ξ δ s s :=
    ⟨hs, le_rfl, fun j hj hj' => hmax.2.2 j hj (hj'.trans hmax.2.1)⟩
  have hlowprob := hhigh' Ω P ξ hξ d v hw s hs₀ hgrowth
  have hfree : -h ≤ Real.log (heatKernel (s : ℝ) 0) := by
    rw [KPZ.log_heatKernel hs0]
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero]
    linarith only [hlogs]
  have hlogCost : Cdcut * Real.log N / h ≤ q := by
    apply (div_le_iff₀ (show 0 < h by linarith)).mpr
    have Ha : α * (Cdcut + 1) ≤ q :=
      (le_div_iff₀ (by linarith : 0 < Cdcut + 1)).mp (min_le_left _ _)
    have hb' : Cdcut * α ≤ q := by nlinarith only [Ha, hα.le]
    exact (mul_le_mul_of_nonneg_left hlogN hCdcut.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb' (by linarith))
  have hjoinCost : 4 * Cj * Real.exp (-h / 4) ≤ p / 2 * h * q := by
    have H := (div_le_iff₀ (by positivity : 0 < p / 2 * q)).mp hjh
    calc
      _ ≤ 4 * Cj * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by linarith)) (by positivity)
      _ ≤ _ := by linarith only [H, show h * (p / 2 * q) = p / 2 * h * q by ring]
  let hit (k : ℕ) := μ.real {p | squareIndex (i : ℤ) (p.2 k) ∈ K k p.1}
  let err (k : ℕ) :=
    μ.real {p | (D - 1) * r < ‖p.2 ((k + 3 * s : ℕ) : ℝ) - p.2 k‖} +
    μ.real {p | velocity η d v P ξ * (3 * s) + z * h <
      freeHeight η d v ξ k ((k + 3 * s : ℕ) : ℝ) (p.2 k) (p.2 ((k + 3 * s : ℕ) : ℝ)) p.1} +
    Cdcut * Real.log N / h + 2 / u ^ 2
  have hper (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) :
      ∃ V : Ω → ℝ, Measurable[noiseSigma ξ (timeSlab 0 ((k + 2 * s : ℕ) : ℝ))] V ∧
        MemLp V 2 P ∧ condExp (noiseSigma ξ (timeSlab 0 k)) P V =ᵐ[P] 0 ∧
        (∫ ω, V ω ^ 2 ∂P) ≤ (M : ℝ) ^ 2 * n' ∧
        (p / 2) * h * hit k ≤ (∫ ω, Z ω * V ω ∂P) + (p / 2) * h * (err k + q) := by
    obtain ⟨K', hm, hhcard, hae⟩ := forecastTwo_fill_list hn' (hK k hk) (hcard k)
    obtain ⟨jk, hmj, pts, pred, hpredm, hpredEq, hbad⟩ := hpred hξ hw hrun.1 (hcuts k hk).1
      (by omega) (hcuts k hk).2 hm (fun ω => (hhcard ω).1) (z := z) hD.le hh hu le_rfl hlogs him
    have hcoef (l : Fin 2 → ℤ) : p / 2 ≤ P.real {ω |
        forecastTwo_diskTest η d v ξ (k + s) (k + 2 * s) (forecastTwo_center i l)
          (R * r) (velocity η d v P ξ * s + (L + 3) * h) ω = 1} := by
      let x := forecastTwo_center i l
      have hlen : (k : ℝ) + 2 * s - (k + s) = s := by ring
      have hh' : (k : ℝ) + s + 2 ≤ k + 2 * s := by linarith
      let U := velocity η d v P ξ * s + (L + 3) * h
      have hhi := Box.height_event_law (η := η) (d := d) (v := v) hw.d_pos hw.v_pos.le le_top
        hξ.toIsWhiteNoise hh' x x (S := Ici (U + 2 * h)) measurableSet_Ici
      rw [hlen] at hhi
      have hPL : p ≤ P.real {ω | U + 2 * h ≤ twoEndedHeight η d v ξ (k + s) (k + 2 * s) x x ω} := by
        unfold Measure.real
        rw [show {ω | U + 2 * h ≤ twoEndedHeight η d v ξ (k + s) (k + 2 * s) x x ω} =
          {ω | twoEndedHeight η d v ξ (k + s) (k + 2 * s) x x ω ∈ Ici (U + 2 * h)} from rfl, hhi]
        exact (by
          change p ≤ P.real {ω | U + 2 * h ≤ twoEndedHeight η d v ξ 0 s 0 0 ω}
          dsimp only [U]
          rw [show velocity η d v P ξ * s + (L + 3) * h + 2 * h =
            velocity η d v P ξ * s + (L + 5) * h by ring]
          exact hlowprob)
      have hscale : ((k : ℝ) + 2 * s - (k + s)) * twoEndedGrowthSize η d v P ξ
          ((k : ℝ) + 2 * s - (k + s)) ≤ 4 * r ^ 2 := by
        rw [hlen, hr2]
        have hAh : twoEndedGrowthSize η d v P ξ s ≤ h := le_max_left _ _
        refine (mul_le_mul_of_nonneg_left hAh hs0.le).trans ?_
        rw [pow_succ] at him'
        rw [mul_comm (4 : ℝ)]
        exact him'.le
      have hdisk' := hdisk hξ hw.d_pos hw.v_pos hh' x (L := U) hR hL2
        hscale hr0.le (by rwa [hlen])
      rw [hlen] at hdisk'
      have htmp := ENNReal.toReal_mono (by finiteness) hdisk'
      rw [ENNReal.toReal_add (measure_ne_top P _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at htmp
      have := hPL.trans htmp
      rw [show {ω | forecastTwo_diskTest η d v ξ (k + s) (k + 2 * s) x (R * r) U ω = 1} =
          {ω | ENNReal.ofReal (Real.exp (U - Real.log (heatKernel (s : ℝ) 0))) ≤
            forecastTwo_diskMass η d v ξ (k + s) (k + 2 * s) x (R * r) ω} by
          ext ω
          by_cases h : ENNReal.ofReal (Real.exp (U - Real.log (heatKernel (s : ℝ) 0))) ≤
              forecastTwo_diskMass η d v ξ (k + s) (k + 2 * s) x (R * r) ω <;>
            simp only [forecastTwo_diskTest, hlen, mem_ofPred_eq, h, ite_true, ite_false, zero_ne_one]]
      unfold Measure.real
      linarith only [this, hRtail]
    obtain ⟨V, hVm, hV₂, hV₀, hVvar, hVcov⟩ := forecastTwo_trial_at hassoc hξ (η := η)
      hw.d_pos hw.d_le_one hw.v_pos (by exact_mod_cast (hcuts k hk).1)
      (by exact_mod_cast (show 2 ≤ s by omega)) (by exact_mod_cast (hcuts k hk).2)
      (L := L) hh hCj.le (show 0 < p / 2 by positivity) i M hM hMR hm (fun ω => (hhcard ω).2)
      (hj hξ hw (by exact_mod_cast (hcuts k hk).1) (by exact_mod_cast (show 2 ≤ s by omega))
        (by exact_mod_cast (hcuts k hk).2)) jk hmj pts pred hpredm hpredEq hcoef
    have hcast : ((↑(k + 2 * s) : ℝ)) = (k : ℝ) + 2 * s := by push_cast; rfl
    refine ⟨V, by rw [hcast]; exact hVm, hV₂, hV₀, hVvar, ?_⟩
    let good := {p : Ω × Path | squareIndex (i : ℤ) (p.2 k) ∈ K' p.1 ∧ Z p.1 ≤ pred p.1 + L * h}
    let bad := {p : Ω × Path | squareIndex (i : ℤ) (p.2 k) ∈ K' p.1 ∧ pred p.1 + L * h < Z p.1}
    have hsubset : {p : Ω × Path | squareIndex (i : ℤ) (p.2 k) ∈ K k p.1} ≤ᵐ[μ] good ∪ bad := by
      rw [← hfst] at hae
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hae] with w hw hw'
      rcases le_or_gt (Z w.1) (pred w.1 + L * h) with H | H
      · exact Or.inl ⟨hw hw', H⟩
      · exact Or.inr ⟨hw hw', H⟩
    have hbad' : μ.real bad ≤ err k := by
      refine hbad.trans ?_
      dsimp only [err]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hlogCost, huq]
    have hp' : hit k ≤ μ.real good + err k :=
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsubset)).trans
        ((measureReal_union_le _ _).trans (add_le_add_right hbad' _))
    have hmul := mul_le_mul_of_nonneg_left hp' (show 0 ≤ p / 2 * h by positivity)
    change (p / 2) * h * μ.real good ≤
      (∫ ω, Z ω * V ω ∂P) + 4 * Cj * Real.exp (-h / 4) at hVcov
    linarith only [hmul, hVcov, hjoinCost]
  choose V hVm hV₂ hV₀ hVvar hVcov using hper
  let W (k : ℕ) (ω : Ω) : ℝ := if hk : k ∈ Finset.Ico a (a + n) then V k hk ω else 0
  have hW (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) : W k = V k hk := by
    funext ω; simp only [W, dite_eq_left hk]
  have hF₂ := Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise 0 N (by simpa only [zero_add] using hN0) 0 0 2 (by norm_num)
  have hZ₂ : MemLp Z 2 P := hF₂.add (memLp_const _)
  have hupper := forecastTwo_temporal_covariance hξ.toIsWhiteNoise (a := a) (n := n) (d := 2 * s)
    hn (by omega) hZ₂ (V := W) (B := (M : ℝ) ^ 2 * n') (by positivity)
    (fun k hk => hW k hk ▸ hVm k hk) (fun k hk => hW k hk ▸ hV₂ k hk)
    (fun k hk => hW k hk ▸ hV₀ k hk) (fun k hk => hW k hk ▸ hVvar k hk)
  have hvariance : variance Z P = variance (twoEndedHeight η d v ξ 0 N 0 0) P := by
    unfold Z freeHeight
    exact variance_add_const hF₂.aestronglyMeasurable _
  have herr : runAverage a n err ≤ 4 * q := by
    simp only [err, runAverage_add', runAverage_const' hn, huq]
    have H := add_le_add (add_le_add (add_le_add hdistTail hcrossTail) hlogCost) (le_refl q)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      H.trans_eq (show q + q + q + q = 4 * q by ring)
  have hrow := runAverage_le (a := a) (n := n) (f := fun k => p / 2 * h * hit k)
    (g := fun k => (∫ ω, Z ω * W k ω ∂P) + p / 2 * h * (err k + q)) (fun k hk => by
      rw [hW k hk]
      exact hVcov k hk)
  rw [runAverage_mul', runAverage_add', runAverage_mul', runAverage_add', runAverage_const' hn] at hrow
  have hvfactor : ((↑(2 * s) : ℝ) * ((M : ℝ) ^ 2 * n') / n) ≤ (4 * (M : ℝ)) ^ 2 * (n' / T) := by
    have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h := (show (N : ℝ) ≤ 8 * (n : ℝ) by exact_mod_cast hnN)
    rw [hNT, Nat.cast_mul] at h
    apply (div_le_iff₀ hn0).mpr
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply (le_div_iff₀ hT0).mpr
    push_cast
    nlinarith only [mul_nonneg (show 0 ≤ (M : ℝ) ^ 2 * n' by positivity)
      (show 0 ≤ 8 * (n : ℝ) - s * T by linarith)]
  have hupper' := hupper.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvfactor) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hvariance] at hupper'
  have hhpos : 0 < p / 2 * h := by positivity
  change runAverage a n hit ≤ ε + C * _ / h * _
  apply le_of_mul_le_mul_left _ hhpos
  refine (hrow.trans (add_le_add hupper' (mul_le_mul_of_nonneg_left
    (show runAverage a n err + q ≤ ε by linarith only [herr, hqε, hq.le]) hhpos.le))).trans_eq ?_
  dsimp only [C]
  field_simp
  ring

end KPZ
