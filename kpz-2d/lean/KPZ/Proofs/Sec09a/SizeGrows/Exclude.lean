module

public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Sec09a.SizeGrows.Sampled
import KPZ.Proofs.Sec09a.SizeGrows.Join
import KPZ.Proofs.Sec09a.SizeGrows.Shift
import KPZ.Proofs.Sec09a.SizeGrows.Fallback
import KPZ.Proofs.Sec09a.SizeGrows.Payoff
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.Tactic.Linarith

/-!
# Exclusion of small levels

Step 1 of the proof of Proposition 9.17. The upper bound from
the sampled cuts and the lower bound from the trials contradict each other
once the level parameter is small enough.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SizeGrowsProof

private theorem fixed_second {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    {C b a ℓ : ℝ} (hC : 0 < C) (hb : 0 < b) (hℓ : 1 ≤ ℓ)
    (hmean : |(∫ ω, Y ω ∂P) - a| ≤ 256 * b)
    (hstd : Real.sqrt (variance Y P) ≤ C * b / Real.sqrt ℓ) :
    (∫ ω, (Y ω - a) ^ 2 ∂P) ≤ (C ^ 2 + 256 ^ 2) * b ^ 2 := by
  let Z (ω : Ω) := Y ω - a
  have hZ : MemLp Z 2 P := hY.sub (memLp_const a)
  have hmeanZ : (∫ ω, Z ω ∂P) = (∫ ω, Y ω ∂P) - a := by
    change (∫ ω, Y ω - a ∂P) = _
    rw [integral_sub (hY.integrable one_le_two) (integrable_const a),
      integral_const, probReal_univ, one_smul]
  have hv : variance Z P = variance Y P := by
    simpa only [Z, sub_eq_add_neg] using variance_add_const hY.aestronglyMeasurable (-a)
  have hs : Real.sqrt (variance Y P) ≤ C * b := hstd.trans
    (div_le_self (mul_nonneg hC.le hb.le) (Real.one_le_sqrt.mpr hℓ))
  have hs2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt (variance_nonneg _ _)] at hs2
  have hm := pow_le_pow_left₀ (abs_nonneg _) hmean 2
  rw [sq_abs] at hm
  have he := variance_eq_sub hZ
  change variance Z P = (∫ ω, Z ω ^ 2 ∂P) - (∫ ω, Z ω ∂P) ^ 2 at he
  rw [hmeanZ, hv] at he
  change (∫ ω, Z ω ^ 2 ∂P) ≤ _
  nlinarith only [he, hs2, hm]

/-- At one uniform positive value of the parameter, the level conditions are incompatible. -/
theorem exclude_level (hroom : RoomForAttempts.Stmt) (htrial : OneAttempt.Stmt) (hcap : LevelCap.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
        ∀ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ), ¬ IsLevel η Cw ε P ξ d v N s a b ℓ := by
  obtain ⟨U, hU, upper⟩ := sampled_upper η Cw hCw
  obtain ⟨J, hJ, join⟩ := join_exterior η Cw hCw
  obtain ⟨εr, hεr, room⟩ := hroom η Cw hCw 0.01 (by norm_num)
  obtain ⟨εt, hεt, trial⟩ := oneAttempt_at_time htrial η Cw hCw
  obtain ⟨εc, C, _, hεc, hC, _, cap⟩ := hcap η Cw hCw
  let M := 1000 * (C ^ 2 + 256 ^ 2 + 1)
  let L := Real.log (2 * Real.pi) + 2
  have hM : 0 < M := by dsimp only [M]; positivity
  have hL : 0 ≤ L := by
    have h := Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith only [Real.one_le_pi_div_two])
    dsimp only [L]
    linarith only [h]
  let ε₁ := (200000 * (M + L + 1))⁻¹
  let ε₂ := (100 * (U + J + 1))⁻¹
  let ε := min εr (min εt (min εc (min ε₁ ε₂)))
  have hε₁ : 0 < ε₁ := by dsimp only [ε₁]; positivity
  have hε₂ : 0 < ε₂ := by dsimp only [ε₂]; positivity
  have hε : 0 < ε := lt_min hεr (lt_min hεt (lt_min hεc (lt_min hε₁ hε₂)))
  have hεt' : ε ≤ εt := (min_le_right _ _).trans (min_le_left _ _)
  have hεc' : ε ≤ εc := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε₁' : ε ≤ ε₁ := (((min_le_right _ _).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have hε₂' : ε ≤ ε₂ := (((min_le_right _ _).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)
  have hε₂b : ε * (100 * (U + J + 1)) ≤ 1 := by
    apply (le_div_iff₀ (by positivity : 0 < 100 * (U + J + 1))).1
    simpa only [one_div] using hε₂'
  have hεone : ε ≤ 1 := by
    have hh : (1 : ℝ) ≤ 100 * (U + J + 1) := by linarith only [hU, hJ]
    exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hε.le :
      ε ≤ ε * (100 * (U + J + 1))).trans hε₂b
  refine ⟨ε, hε, hεone, ?_⟩
  intro Ω _ P _ ξ hξ d v N s a b ℓ hlev
  have hbase := hlev.1
  obtain ⟨_, _, hw, hN, hs, _, hb, hℓ, _, _, _, _, _, hℓb, hsbN, _, _⟩ := hlev.1
  have hℓlarge : 200000 * (M + L + 1) ≤ ℓ := by
    have hd : 0 < 200000 * (M + L + 1) := by positivity
    have h₁ : ε * (200000 * (M + L + 1)) ≤ 1 :=
      (le_div_iff₀ hd).1 (by simpa only [one_div] using hε₁')
    apply le_trans _ hℓ
    exact (le_div_iff₀ hε).2 (by simpa only [mul_comm ε] using h₁)
  have hℓ2 : 2 ≤ ℓ := by linarith only [hℓlarge, hM, hL]
  have hsb := levelSbar_ge (s := s) (by linarith only [hℓ2])
  have hsbN' : 16 * levelSbar s ℓ ≤ N := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right ε (1 / 16)) (Nat.cast_nonneg N)
    have h' : (16 : ℝ) * (levelSbar s ℓ : ℝ) ≤ N := by linarith only [hsbN, hh]
    exact_mod_cast h'
  have hN64 : 64 ≤ N := by omega
  have hsN : s ≤ N := by omega
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hεb : 1 ≤ ε * b := by linarith only [hℓb, hℓ2, hlogN]
  have hlog_s : Real.log s ≤ b := by
    have hln := Real.log_le_log (by linarith only [hs2] : (0 : ℝ) < s) (Nat.cast_le.2 hsN)
    have hεb_le := mul_le_mul_of_nonneg_right hεone (by linarith only [hb] : 0 ≤ b)
    linarith only [hln, hℓb, hℓ2, hεb_le]
  let γ := velocity η d v P ξ
  let n := levelAttempts ℓ
  let j₀ : Fin n := ⟨0, attempts_pos (by linarith only [hℓ2])⟩
  obtain ⟨x, y, hxy, hsquare, hsep, _, hint, hroom⟩ :=
    room Ω P ξ hξ ε (min_le_left _ _) d v N s a b ℓ hlev
  have hsCap : s ≤ 6 * levelSbar s ℓ := by omega
  obtain ⟨_, hmean, hstd⟩ := cap Ω P ξ hξ ε hεc' d v N s a b ℓ hbase s hs hsCap
  have hy2 := Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
    hξ.toIsWhiteNoise 0 s (by linarith) 0 0 2 (by simp)
  have hmoment := fixed_second hy2 hC (show 0 < b by linarith only [hb])
    (show 1 ≤ ℓ by linarith only [hℓ2]) hmean hstd
  have hprob_le : Real.exp (-(n : ℝ) * Real.exp (-(0.88 * ℓ))) ≤
      (1000 * (M + L + 1))⁻¹ := (failure_le_inv hℓ2).trans
    (inv_anti₀ (by positivity) (by linarith only [hℓlarge]))
  let FullMean := ∫ ω, freeHeight η d v ξ 0 N 0 0 ω ∂P
  let E (k : ℕ) := ∫ ω,
    (⨅ j, exteriorValue η d v ξ N k s (levelSbar s ℓ) (x k j ω) (y k j ω) ω) ∂P
  have hpoint (k : ℕ) (hk : k ∈ levelRun N) :
      E k + (γ * s + 0.08 * b) - J ≤ FullMean := by
    let r : ℝ := k
    let R := 2 * ℓ * Real.sqrt (s * b)
    let z := γ * s + 0.085 * b
    let Q (w : Plane × Plane) := ENNReal.ofReal (Real.exp z / heatKernel s (w.2 - w.1))
    have hQ : Measurable Q := by
      unfold Q heatKernel
      fun_prop
    have hx (j : Fin n) : Measurable[noiseSigma ξ (timeSlab r (r + s))ᶜ] (x k j) := by
      change Measurable[noiseSigma ξ (timeSlab (k : ℝ) ((k : ℝ) + (s : ℝ)))ᶜ] (x k j)
      rw [← Nat.cast_add]
      exact (hxy k hk j).1
    have hy (j : Fin n) : Measurable[noiseSigma ξ (timeSlab r (r + s))ᶜ] (y k j) := by
      change Measurable[noiseSigma ξ (timeSlab (k : ℝ) ((k : ℝ) + (s : ℝ)))ᶜ] (y k j)
      rw [← Nat.cast_add]
      exact (hxy k hk j).2
    have hsep' (i j : Fin n) (ω : Ω) (hij : i ≠ j) : 2 * (R + d / 8) < ‖x k i ω - x k j ω‖ := by
      have hh := hsep k hk i j ω hij
      dsimp only [R]
      linarith only [hw.d_le_one, hh]
    obtain ⟨B, hB, hfail, hsucc⟩ := disk_trial_failure hξ hw.d_pos hw.v_pos.le
      (by linarith only [hs2] : r < r + s) (x k) (y k) hx hy hsep' Q hQ fun j ω => by
        obtain ⟨c, hxc, hyc⟩ := hsquare k hk j ω
        exact trial Ω P ξ hξ ε d v N s a b ℓ hεt' hbase r c (x k j ω) (y k j ω) hxc hyc
    let Z (ω : Ω) := twoEndedHeight η d v ξ r (r + s) (x k j₀ ω) (y k j₀ ω) ω - γ * s
    obtain ⟨hZ, hZeq⟩ := random_height_sq hξ hw.d_pos hw.v_pos.le r hs2 (γ * s)
      (x k j₀) (y k j₀) (hx j₀) (hy j₀)
    change MemLp Z 2 P at hZ
    change (∫ ω, Z ω ^ 2 ∂P) = _ at hZeq
    have hZb : (∫ ω, Z ω ^ 2 ∂P) ≤ M / 1000 * b ^ 2 := by
      rw [hZeq]
      exact hmoment.trans (by dsimp only [M]; nlinarith only [sq_nonneg b])
    let W (ω : Ω) := z - Z ω ^ 2 / (M * b) -
      B.indicator (fun _ => (M + L + 0.085) * b) ω
    obtain ⟨hW, havg, hWs, hWf⟩ := payoff_estimate hZ (by linarith only [hb]) hM hL hZb hB
      (hfail.trans hprob_le)
    have hF := (Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
      hξ.toIsWhiteNoise r (r + s) (by linarith only [hs2])).1
    have hpay : ∀ᵐ ω ∂P, ∃ j, W ω ≤ freeHeight η d v ξ k (k + s : ℕ) (x k j ω) (y k j ω) ω := by
      filter_upwards [hF, hsucc] with ω hmass hsuccω
      by_cases h : ω ∈ B
      · obtain ⟨c, hxc, hyc⟩ := hsquare k hk j₀ ω
        have hfree := heat_log_lower hs2 hb hlog_s hxc hyc
        refine ⟨j₀, ?_⟩
        have hh := hWf ω h
        change W ω ≤ γ * s + Z ω - L * b at hh
        simp only [freeHeight, Nat.cast_add, add_sub_cancel_left]
        have hZω : Z ω + γ * s = twoEndedHeight η d v ξ r (r + s)
            (x k j₀ ω) (y k j₀ ω) ω := sub_add_cancel _ _
        change W ω ≤ twoEndedHeight η d v ξ r (r + s) _ _ _ + _
        rw [← hZω]
        linarith only [hh, hfree]
      · obtain ⟨j, hj⟩ := hsuccω h
        refine ⟨j, ?_⟩
        have hh := trial_to_freeHeight (η := η) (by linarith only [hs2])
          (hmass (x k j ω) (y k j ω)) hj
        exact (hWs ω h).trans (by simpa only [r, Nat.cast_add] using hh)
    have hj := join Ω P ξ hξ d v hw hk hs hsb hsbN' (x k) (y k) W hW hpay (hint k hk).1
    change E k + (∫ ω, W ω ∂P) - J ≤ FullMean at hj
    exact (sub_le_sub_right (add_le_add_right havg _) _).trans hj
  have hlower := levelRunAverage_mono fun k hk => hpoint k hk
  change levelRunAverage N (fun k => E k + (γ * s + 0.08 * b) - J) ≤
    levelRunAverage N (fun _ => FullMean) at hlower
  simp only [add_sub_assoc] at hlower
  rw [levelRunAverage_add, levelRunAverage_const hN64, levelRunAverage_const hN64] at hlower
  have hupper := upper Ω P ξ hξ ε d v N s a b ℓ hbase
  let Es := levelRunAverage N (fun k => ∫ p, sampledExteriorValue η d v ξ N k s (levelSbar s ℓ) p
    ∂heightSampledLaw η d v P ξ N)
  change Es - 0.01 * b ≤ levelRunAverage N E at hroom
  change FullMean ≤ Es + γ * s + U * (ε * b) at hupper
  have hsmall : (U + J) * (ε * b) ≤ b / 100 := by
    have hh := mul_le_mul_of_nonneg_right hε₂b (show 0 ≤ b by linarith only [hb])
    nlinarith only [hh, mul_nonneg hε.le (show 0 ≤ b by linarith only [hb])]
  have hJ' := mul_le_mul_of_nonneg_left hεb hJ.le
  linarith only [hroom, hupper, hlower, hsmall, hJ', hb]

end KPZ.SizeGrowsProof
