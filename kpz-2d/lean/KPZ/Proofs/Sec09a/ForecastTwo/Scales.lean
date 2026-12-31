module

public import KPZ.Statements.Sec09a.Sampled
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scales for the three-block forecast

The comparison at the record scale and the uniform logarithmic losses in
Step 2 of the proof of Lemma 9.11.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ

/-- A maximum of the growth ratio bounds the growth envelope up to the horizon. -/
public theorem forecastTwo_record_upper {Ω : Type*} [MeasurableSpace Ω]
    {η : Mollifier} {d v δ : ℝ} {P : Measure Ω} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    {s j : ℕ} {N : ℝ} (hmax : IsRatioMax η d v P ξ δ s N)
    (hj : 4 ≤ j) (hjN : (j : ℝ) ≤ N) :
    hatGrowthSize η d v P ξ j ≤ hatGrowthSize η d v P ξ s * ((j : ℝ) / s) ^ δ := by
  have hs : (0 : ℝ) < s := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hmax.1)
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos hj' δ)).mp (hmax.2.2 j hj hjN)
  rw [Real.div_rpow hj'.le hs.le, ← mul_div_assoc, ← div_mul_eq_mul_div]
  exact h

/-- The record ratio is at least the ratio at time four. -/
public theorem forecastTwo_record_lower {Ω : Type*} [MeasurableSpace Ω]
    {η : Mollifier} {d v δ : ℝ} {P : Measure Ω} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    {s : ℕ} {N : ℝ} (hmax : IsRatioMax η d v P ξ δ s N) :
    ((s : ℝ) / 4) ^ δ ≤ hatGrowthSize η d v P ξ s := by
  have hs : (0 : ℝ) < s := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hmax.1)
  have h4N : (4 : ℝ) ≤ N :=
    (show (4 : ℝ) ≤ s by exact_mod_cast hmax.1).trans hmax.2.1
  have h4 : 1 ≤ hatGrowthSize η d v P ξ 4 :=
    le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (le_max_left _ _)
  have hr := hmax.2.2 4 le_rfl (by exact_mod_cast h4N)
  have hp : (0 : ℝ) < (4 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) _
  have h := (le_div_iff₀ (Real.rpow_pos_of_pos hs δ)).mp
    (le_trans (div_le_div_of_nonneg_right h4 hp.le) hr)
  simpa only [Nat.cast_ofNat, Real.div_rpow hs.le (by norm_num : (0 : ℝ) ≤ 4),
    one_div, inv_mul_eq_div] using h

/-- When the time horizon is at most `s²`, its logarithm is small at the record scale. -/
public theorem forecastTwo_eventually_log {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ {s N : ℝ}, B ≤ s → 0 < N → N ≤ s ^ 2 →
      Real.log N ≤ ε * (s / 4) ^ δ := by
  have h4 : 0 < (4 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) _
  have h := (isLittleO_log_rpow_atTop hδ).def
    (c := ε / (2 * (4 : ℝ) ^ δ)) (by positivity)
  obtain ⟨B, hB⟩ := eventually_atTop.1 h
  refine ⟨max 1 B, fun {s N} hs hN hsN => ?_⟩
  have hs₀ : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs)
  have hB' := hB s ((le_max_right _ _).trans hs)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs₀.le _)] at hB'
  calc
    Real.log N ≤ Real.log (s ^ 2) := Real.log_le_log hN hsN
    _ = 2 * Real.log s := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (ε / (2 * (4 : ℝ) ^ δ) * s ^ δ) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hB') (by norm_num)
    _ = ε * (s / 4) ^ δ := by
      rw [Real.div_rpow hs₀.le (by norm_num)]
      ring

private theorem hat_one_le {Ω : Type*} [MeasurableSpace Ω]
    (η : Mollifier) (d v : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) :
    1 ≤ hatGrowthSize η d v P ξ t :=
  le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (le_max_left _ _)

/-- Both hypotheses at length `3s` follow uniformly from the record condition. -/
public theorem forecastTwo_crossing_scales {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 100)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ B : ℝ, 48 ≤ B ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (η : Mollifier) (d v : ℝ)
      (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (s T i : ℕ),
      B ≤ T → T ≤ s → IsRatioMax η d v P ξ δ s (s * T : ℕ) →
      s * hatGrowthSize η d v P ξ s < (4 : ℝ) ^ (i + 1) →
      let h := hatGrowthSize η d v P ξ s
      let N : ℝ := (s * T : ℕ)
      let b := (4 : ℝ) ^ i / (3 * s)
      Real.log N ≤ ε * h ∧ 1 ≤ b ∧
      (3 * s) * Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N *
        twoEndedGrowthSize η d v P ξ N) ≤ N ∧
      Real.log N + (hatGrowthSizeMax η d v P ξ N + Real.log N) * (3 * s) / N +
        deficit η d v P ξ (3 * s) + hatGrowthSize η d v P ξ (9 * s) ≤ 240 * b := by
  obtain ⟨B₁, hB₁⟩ := forecastTwo_eventually_log hδ hε
  obtain ⟨B₂, hB₂⟩ := forecastTwo_eventually_log (δ := 1) (ε := 1 / 12)
    (by norm_num) (by norm_num)
  obtain ⟨B₃, hB₃⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hδ).eventually_ge_atTop 12)
  refine ⟨max 48 (max B₁ (max B₂ (4 * B₃))), le_max_left .., ?_⟩
  intro Ω _ η d v P ξ s T i hT hTs hmax himesh'
  let h := hatGrowthSize η d v P ξ s
  let N : ℝ := (s * T : ℕ)
  let b := (4 : ℝ) ^ i / (3 * s)
  change Real.log N ≤ ε * h ∧ 1 ≤ b ∧
    (3 * s) * Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N * twoEndedGrowthSize η d v P ξ N) ≤ N ∧
    Real.log N + (hatGrowthSizeMax η d v P ξ N + Real.log N) * (3 * s) / N +
      deficit η d v P ξ (3 * s) + hatGrowthSize η d v P ξ (9 * s) ≤ 240 * b
  have hN : N = (s : ℝ) * T := Nat.cast_mul _ _
  have hB (x : ℝ) (hx : x ≤ max 48 (max B₁ (max B₂ (4 * B₃)))) : x ≤ (T : ℝ) :=
    hx.trans hT
  have ht48 := hB 48 (le_max_left ..)
  have ht : (0 : ℝ) < T := by linarith only [ht48]
  have ht1 : (1 : ℝ) ≤ T := by linarith only [ht48]
  have hts : (T : ℝ) ≤ s := by exact_mod_cast hTs
  have hs4 := hmax.1
  have hs : (0 : ℝ) < s := ht.trans_le hts
  have hs4R : (4 : ℝ) ≤ s := by exact_mod_cast hs4
  have hN0 : 0 < N := by rw [hN]; positivity
  have hh : 1 ≤ h := hat_one_le η d v P ξ s
  have hrl := forecastTwo_record_lower hmax
  have hlog : Real.log N ≤ ε * h := by
    refine (hB₁ ((hB B₁ ((le_max_left _ _).trans (le_max_right _ _))).trans hts)
      hN0 ?_).trans (mul_le_mul_of_nonneg_left hrl hε.le)
    rw [hN, pow_two]
    exact mul_le_mul_of_nonneg_left hts hs.le
  have hh12 : 12 ≤ h := (hB₃ _ (by
    have := (hB (4 * B₃) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hts
    linarith : B₃ ≤ (s : ℝ) / 4)).trans hrl
  rw [pow_succ] at himesh'
  have hb : h / 12 < b := by
    dsimp [b]
    apply (lt_div_iff₀ (by positivity : 0 < 3 * (s : ℝ))).2
    linarith only [himesh']
  have hb1 : 1 ≤ b := (show 1 ≤ h / 12 by linarith).trans hb.le
  have hrec (j : ℕ) (hj : 4 ≤ j) (hjN : (j : ℝ) ≤ N) {u : ℝ}
      (hu : 1 ≤ u) (hju : (j : ℝ) / s ≤ u) :
      hatGrowthSize η d v P ξ j ≤ h * u :=
    (forecastTwo_record_upper hmax hj hjN).trans <| mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (by positivity) hju hδ.le).trans
        (Real.rpow_le_self_of_one_le hu (by linarith))) (by linarith)
  have h4N : (4 : ℝ) ≤ N := by
    rw [hN]
    exact hs4R.trans (le_mul_of_one_le_right hs.le ht1)
  have hrecN : hatGrowthSize η d v P ξ N ≤ h * T := by
    exact hrec (s * T) (by exact_mod_cast (show (4 : ℝ) ≤ (↑(s * T) : ℝ) from h4N))
      le_rfl ht1 ((div_le_iff₀ hs).2 (by change N ≤ _; rw [hN, mul_comm]))
  have hmaxN : hatGrowthSizeMax η d v P ξ N ≤ h * T := by
    have : Nonempty (Finset.Icc 4 ⌊N⌋₊) := ⟨⟨4, Finset.mem_Icc.mpr
      ⟨le_rfl, Nat.le_floor (by exact_mod_cast h4N)⟩⟩⟩
    refine ciSup_le fun j => ?_
    have hj := Finset.mem_Icc.mp j.property
    exact hrec j.val hj.1 ((Nat.le_floor_iff hN0.le).mp hj.2) ht1
      ((div_le_iff₀ hs).2 (by
        rw [mul_comm, ← hN]
        exact (Nat.le_floor_iff hN0.le).mp hj.2))
  have hmultiple (k : ℕ) (hk : 1 ≤ k) (hkT : (k : ℝ) ≤ T) :
      hatGrowthSize η d v P ξ (k * (s : ℝ)) ≤ h * k := by
    have hkN : (↑(k * s) : ℝ) ≤ N := by
      rw [hN, Nat.cast_mul, mul_comm (k : ℝ)]
      exact mul_le_mul_of_nonneg_left hkT hs.le
    have hks : 4 ≤ k * s := hs4.trans (Nat.le_mul_of_pos_left _ hk)
    have hdiv : (↑(k * s) : ℝ) / s ≤ k := by
      rw [Nat.cast_mul, mul_div_cancel_right₀ _ hs.ne']
    simpa only [Nat.cast_mul] using hrec (k * s) hks hkN (by exact_mod_cast hk) hdiv
  have h3 : hatGrowthSize η d v P ξ (3 * s) ≤ h * 3 := by
    simpa only [Nat.cast_ofNat] using hmultiple 3 (by decide)
      ((by norm_num : (↑(3 : ℕ) : ℝ) ≤ 48).trans ht48)
  have h9 : hatGrowthSize η d v P ξ (9 * s) ≤ h * 9 := by
    simpa only [Nat.cast_ofNat] using hmultiple 9 (by decide)
      ((by norm_num : (↑(9 : ℕ) : ℝ) ≤ 48).trans ht48)
  have hD : deficit η d v P ξ (3 * s) ≤ h * 3 := by
    have hd : 1 + deficit η d v P ξ (3 * s) ≤ hatGrowthSize η d v P ξ (3 * s) :=
      le_max_right (twoEndedGrowthSize η d v P ξ (3 * s))
      (1 + deficit η d v P ξ (3 * s))
    exact (by linarith only [hd] : deficit η d v P ξ (3 * s) ≤ _).trans h3
  have hlogh : Real.log N ≤ h := hlog.trans (mul_le_of_le_one_left (zero_le_one.trans hh) hε')
  have hcost : (hatGrowthSizeMax η d v P ξ N + Real.log N) * (3 * s) / N ≤ 6 * h := by
    apply (div_le_iff₀ hN0).2
    calc
      _ ≤ (h * T + h) * (3 * s) := by gcongr
      _ ≤ 6 * h * N := by
        rw [hN]
        nlinarith only [mul_nonneg (show 0 ≤ h * s by positivity)
          (show 0 ≤ (T : ℝ) - 1 by linarith)]
  have htotal := add_le_add (add_le_add (add_le_add hlogh hcost) hD) h9
  refine ⟨hlog, hb1, ?_, htotal.trans ?_⟩
  swap
  · have hb0 : 0 ≤ b := by linarith
    linarith only [hb, hb0]
  have hpos : (0 : ℝ) < (4 : ℝ) ^ i := by positivity
  have hnum : h * s < (4 : ℝ) ^ i * 4 := by linarith only [himesh']
  have hA : twoEndedGrowthSize η d v P ξ N ≤ h * T :=
    (le_max_left _ _).trans hrecN
  have harg : ((4 : ℝ) ^ i)⁻¹ * N * twoEndedGrowthSize η d v P ξ N ≤ 4 * (T : ℝ) ^ 2 := by
    rw [inv_mul_eq_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ hpos).2
    calc
      N * twoEndedGrowthSize η d v P ξ N ≤ N * (h * T) :=
        mul_le_mul_of_nonneg_left hA hN0.le
      _ = (h * s) * (T : ℝ) ^ 2 := by rw [hN]; ring
      _ ≤ _ := by
        calc
          _ ≤ ((4 : ℝ) ^ i * 4) * (T : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hnum.le (sq_nonneg _)
          _ = _ := by ring
  have hB2T : B₂ ≤ (T : ℝ) :=
    hB _ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have htlog := hB₂ hB2T ht (show (T : ℝ) ≤ (T : ℝ) ^ 2 by
    rw [pow_two]
    exact le_mul_of_one_le_right ht.le ht1)
  rw [Real.rpow_one] at htlog
  have hlog6 : Real.log 6 ≤ 6 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hsmall : Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N *
      twoEndedGrowthSize η d v P ξ N) ≤ (T : ℝ) / 3 := by
    have ha : 0 < 2 + ((4 : ℝ) ^ i)⁻¹ * N * twoEndedGrowthSize η d v P ξ N := by
      unfold twoEndedGrowthSize
      positivity
    calc
      _ ≤ Real.log (6 * (T : ℝ) ^ 2) := Real.log_le_log ha (by
        linarith only [harg, show (1 : ℝ) ≤ (T : ℝ) ^ 2 from one_le_pow₀ ht1])
      _ = Real.log 6 + 2 * Real.log T := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      _ ≤ _ := by linarith only [hlog6, htlog, ht48]
  calc
    _ ≤ (3 * (s : ℝ)) * ((T : ℝ) / 3) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by rw [hN]; ring

/-- At the forecast mesh the crossing has bounded information and bounded scaled displacement. -/
public theorem forecastTwo_crossing (hsampled : SampledInterval.partII.Stmt)
    (hprescribed : PrescribedEnds.partII.Stmt) (η : Mollifier) {Cw δ ε : ℝ} (hCw : 1 ≤ Cw)
    (hδ : 0 < δ) (hδ' : δ < 1 / 100) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ B Cd Ci : ℝ, 48 ≤ B ∧ 0 < Cd ∧ 0 < Ci ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    ∀ N a n s T i : ℕ, IsForecastRun N a n → N = s * T → B ≤ T → T ≤ s →
      IsRatioMax η d v P ξ δ s N →
      s * hatGrowthSize η d v P ξ s < (4 : ℝ) ^ (i + 1) →
    (∀ k ∈ Finset.Ico a (a + n), Integrable (fun p : Ω × Path =>
      ‖p.2 ((k + 3 * s : ℕ) : ℝ) - p.2 k‖ ^ 2) (heightSampledLaw η d v P ξ N)) ∧
    meanSquaredDisplacement η d v P ξ N a n (3 * s) ≤ Cd * (4 : ℝ) ^ i ∧
    crossingInfoPast η d v P ξ N a n (3 * s) i ≤ ENNReal.ofReal Ci ∧
    crossingInfoFuture η d v P ξ N a n (3 * s) i ≤ ENNReal.ofReal Ci ∧
    Real.log N ≤ ε * hatGrowthSize η d v P ξ s := by
  obtain ⟨B, hB, hscales⟩ := forecastTwo_crossing_scales hδ hδ' hε hε'
  obtain ⟨Cd, hCd, hdisp⟩ := hprescribed η Cw hCw 240 (by norm_num)
  obtain ⟨Ci, hCi, hinfo⟩ := hsampled η Cw hCw
  refine ⟨B, Cd, Ci + Real.log (1 + Cd), hB, hCd,
    add_pos_of_pos_of_nonneg hCi (Real.log_nonneg (by linarith)), ?_⟩
  intro Ω _ P _ ξ hξ d v hw N a n s T i hrun hN hT hTs hmax hi'
  subst N
  obtain ⟨hlog, hb, hlogT, hbound⟩ := hscales η d v P ξ s T i hT hTs hmax hi'
  have hcut : IsCutRun (s * T) a n := by
    rcases hrun with ⟨h64, hn, ha, he⟩
    exact ⟨h64, by omega, by omega, by omega⟩
  have hs := hmax.1
  have h48 : 48 ≤ T :=
    (by exact_mod_cast (hB.trans hT : (48 : ℝ) ≤ (T : ℝ)))
  have h16 : 16 * (3 * s) ≤ s * T := by
    rw [← mul_assoc, show 16 * 3 = 48 by decide, mul_comm 48 s]
    exact Nat.mul_le_mul_left s h48
  have h3 : 4 ≤ 3 * s := by omega
  have hr : (0 : ℝ) < 3 * (s : ℝ) := by
    have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    positivity
  have hbmul : (↑(3 * s) : ℝ) * ((4 : ℝ) ^ i / (3 * s)) = (4 : ℝ) ^ i := by
    push_cast
    rw [mul_div_cancel₀ _ hr.ne']
  have hbmesh : (↑(3 * s) : ℝ) * ((4 : ℝ) ^ i / (3 * s)) < (4 : ℝ) ^ (i + 1) := by
    rw [hbmul]
    exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)
  have hlogT' : (↑(3 * s) : ℝ) * Real.log (2 + ((4 : ℝ) ^ i)⁻¹ *
      (↑(s * T) : ℝ) * twoEndedGrowthSize η d v P ξ (s * T : ℕ)) ≤ (↑(s * T) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlogT
  have hbound' :
      Real.log (↑(s * T) : ℝ) + (hatGrowthSizeMax η d v P ξ (s * T : ℕ) +
        Real.log (↑(s * T) : ℝ)) * (↑(3 * s) : ℝ) / (↑(s * T) : ℝ) +
        deficit η d v P ξ (3 * s : ℕ) + hatGrowthSize η d v P ξ (3 * (↑(3 * s) : ℝ)) ≤
          240 * ((4 : ℝ) ^ i / (3 * s)) := by
    push_cast
    simpa only [Nat.cast_mul, ← mul_assoc, show (3 : ℝ) * 3 = 9 by norm_num] using hbound
  obtain ⟨hint, hmsd⟩ := hdisp Ω P ξ hξ d v hw (s * T) a n hcut (3 * s) h3 h16 i hlogT'
    _ hb hbmul.ge hbmesh hbound'
  have hmsd' : meanSquaredDisplacement η d v P ξ (s * T : ℕ) a n (3 * s) ≤ Cd * (4 : ℝ) ^ i := by
    rwa [mul_assoc, hbmul] at hmsd
  have hmsd0 : 0 ≤ meanSquaredDisplacement η d v P ξ (s * T : ℕ) a n (3 * s) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hlog_le : Real.log (1 + ((4 : ℝ) ^ i)⁻¹ *
      meanSquaredDisplacement η d v P ξ (s * T : ℕ) a n (3 * s)) ≤ Real.log (1 + Cd) := by
    have hp : (0 : ℝ) < (4 : ℝ) ^ i := by positivity
    apply Real.log_le_log (by positivity)
    rw [inv_mul_eq_div]
    exact add_le_add_right ((div_le_iff₀ hp).2 hmsd') _
  obtain ⟨_, hpast, hfuture⟩ := hinfo Ω P ξ hξ d v hw (s * T) a n hcut (3 * s) h3 h16 i hlogT'
  exact ⟨hint, hmsd', hpast.trans (ENNReal.ofReal_le_ofReal (add_le_add_right hlog_le _)),
    hfuture.trans (ENNReal.ofReal_le_ofReal (add_le_add_right hlog_le _)), hlog⟩

end KPZ
