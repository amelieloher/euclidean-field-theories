module

public import KPZ.Statements.Sec10.Radii
public import KPZ.Statements.Sec10.Localisation
public import KPZ.Statements.Sec10.Contrast
import KPZ.Proofs.Sec10.BoundedRadii.Scale
import KPZ.Proofs.Sec10.BoundedRadii.Signal
import KPZ.Proofs.Sec10.BoundedRadii.Integrals
import KPZ.Proofs.Closed.StationaryHeightBounds
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Sec06.Spread
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec10.MeasurementReduction.StrongUnits
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw
import KPZ.Proofs.Sec10.MeasurementReduction.PointNormalization

/-! Lemma 10.10. Uniform measurement bounds on the bounded interval of strong radii. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open Foundations BoundedRadiiProof

private theorem secondMoment_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure Height} {b B : ℝ} (hB : 0 ≤ B)
    (hi : Integrable (fun h : Height => ∫ x, ‖x‖ ^ 2 ∂maximiser b h 0) μ)
    (hi' : ∀ᵐ h : Height ∂μ, Integrable (fun x => ‖x‖ ^ 2) (maximiser b h 0))
    (hZ : MemLp (fun p : Height × Ω =>
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂maximiser b p.1 0) ^ (2 : ℝ)⁻¹) 2 (μ.prod P))
    (hZ' : eLpNorm (fun p : Height × Ω =>
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂maximiser b p.1 0) ^ (2 : ℝ)⁻¹) 2 (μ.prod P)
      ≤ ENNReal.ofReal B) :
    (∫ h, ∫ x, ‖x‖ ^ 2 ∂maximiser b h 0 ∂μ) ≤ B ^ 2 := by
  let Z (p : Height × Ω) :=
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂maximiser b p.1 0) ^ (2 : ℝ)⁻¹
  have he (p : Height × Ω) : Z p ^ (2 : ℝ) =
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂maximiser b p.1 0 := by
    dsimp only [Z]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    norm_num
  have hnorm : eLpNorm Z 2 (μ.prod P) ^ (2 : ℝ) = ∫⁻ p, Z p ^ (2 : ℝ) ∂(μ.prod P) := by
    rw [eLpNorm_eq_eLpNorm' (f := Z) (by norm_num) (by norm_num) hZ.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    simpa only [enorm_eq_self] using
      (lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := Z) (μ := μ.prod P)
        (by norm_num : (0 : ℝ) < 2)).symm
  have hpow := ENNReal.rpow_le_rpow hZ' (by norm_num : (0 : ℝ) ≤ 2)
  change eLpNorm Z 2 (μ.prod P) ^ (2 : ℝ) ≤ _ at hpow
  rw [hnorm] at hpow
  have hf : AEMeasurable (fun p : Height × Ω =>
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂maximiser b p.1 0) (μ.prod P) := by
    simpa only [← he] using (hZ.aemeasurable.pow_const (2 : ℝ))
  rw [lintegral_congr he, lintegral_prod _ hf] at hpow
  simp only [lintegral_const, measure_univ, mul_one] at hpow
  have hnn : ∀ h : Height, 0 ≤ ∫ x, ‖x‖ ^ 2 ∂maximiser b h 0 :=
    fun h => integral_nonneg fun _ => sq_nonneg _
  rw [← lintegral_congr_ae (hi'.mono fun h hh =>
    ofReal_integral_eq_lintegral_ofReal hh (Eventually.of_forall fun _ => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)] at hpow
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hB] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp hpow

private theorem spread_integral_upper {μ : Measure Height} {T J : ℝ} (hT : 1 ≤ T)
    (hJ : ∀ s ∈ Icc (1 : ℝ) 2, (∫ h, ∫ x, ‖x‖ ^ 2 ∂maximiser (T * s) h 0 ∂μ) ≤ J) :
    let N := fun s : ℝ => (∫ h, ∫ x, ‖x‖ ^ 2 / (2 * T * s) ∂maximiser (T * s) h 0 ∂μ) / s
    IntervalIntegrable N volume 1 2 →
    (Real.log 2)⁻¹ * (∫ s in (1 : ℝ)..2, N s) ≤ J / Real.log 2 := by
  intro N hN
  have hpoint (s : ℝ) (hs : s ∈ Icc 1 2) : N s ≤ J := by
    have hd : 1 ≤ 2 * T * s :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hT) hs.1
    have hn : 0 ≤ ∫ h, ∫ x, ‖x‖ ^ 2 ∂maximiser (T * s) h 0 ∂μ :=
      integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    dsimp only [N]
    simp_rw [integral_div]
    exact (div_le_self (div_nonneg hn (zero_le_one.trans hd)) hs.1).trans
      ((div_le_self hn hd).trans (hJ s hs))
  have hi := intervalIntegral.integral_mono_on (a := 1) (b := 2) (by norm_num)
    hN (intervalIntegrable_const (c := J)) hpoint
  rw [intervalIntegral.integral_const, show (2 : ℝ) - 1 = 1 by norm_num, one_smul] at hi
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))

private theorem flow_at_zero {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (h : Height) (ω : Ω) :
    flow η d v ξ 0 0 h ω = h := by
  unfold flow
  have he : evolve η d v ξ 0 0 h ω = h := by
    funext x
    rw [evolve, ite_eq_right (lt_irrefl (0 : ℝ))]
  rw [he]
  exact ContinuousMap.ext fun x => congrFun (toHeight_of_continuous h.continuous) x

private theorem ratio_bounds {m M q q₀ q₁ x : ℝ}
    (hm : 0 < m) (hq₀ : 0 < q₀) (hx : x ∈ Icc m M) (hq : q ∈ Icc q₀ q₁) :
    q⁻¹ * x ∈ Icc (m / q₁) (M / q₀) := by
  have hqp := hq₀.trans_le hq.1
  rw [← div_eq_inv_mul]
  exact ⟨(div_le_div_of_nonneg_left hm.le hqp hq.2).trans
      (div_le_div_of_nonneg_right hx.1 hqp.le),
    (div_le_div_of_nonneg_right hx.2 hqp.le).trans
      (div_le_div_of_nonneg_left (hm.le.trans (hx.1.trans hx.2)) hq₀ hq.1)⟩

/-- Bounded strong radii, with the two stationary estimates used at the exit scale. -/
public theorem boundedStrongRadiusMeasurements_of (h1 : KPZ.StationaryPathLocalisation.Stmt)
    (h2 : KPZ.StationaryCovarianceContrast.Stmt) : KPZ.BoundedStrongRadiusMeasurements.Stmt := by
  intro η Cw T₀ hw₁ hT₀
  obtain ⟨B, R, hB, hR, hgrowth⟩ := bounded_growth η Cw T₀ hw₁ hT₀
  obtain ⟨KL, hKL, hloc⟩ := h1 η Cw hw₁
  obtain ⟨CL, hCL, hloc⟩ := hloc 2 (by norm_num)
  obtain ⟨CJ, hCJ, hloc⟩ := hloc 2 (by norm_num)
  obtain ⟨KC, _, _, hKC, _, _, _, hcontrast⟩ := h2 η Cw hw₁
  obtain ⟨CC, hCC, hcontrast⟩ := hcontrast 3 (by norm_num)
  obtain ⟨KH, hKH, hheight⟩ := stationaryHeightBounds η Cw hw₁
  obtain ⟨_, _, hheight⟩ := hheight 2 (by norm_num)
  let M := 1 + 2 * CL
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [hCL]
  let D := M * R
  let U := CC * B ^ 2
  have hU : 0 < U := by positivity [zero_lt_one.trans_le hB]
  obtain ⟨m, hm, hsignal⟩ := covariance_signal η Cw D hw₁
  obtain ⟨cI, CI, hcI, hCI, hint⟩ := covariance_integral_bounds U R m hU hR hm
  obtain ⟨b₀, b₁, hb₀, hb⟩ := pointVarianceNormalizationBounds η
  let B₁ := max 1 b₁
  have hB₁ : 0 < B₁ := zero_lt_one.trans_le (le_max_left ..)
  have hcβ : 0 < meanObservationTime := observationTimeLawFacts.2.2.2.2
  let K := 8 + KL * R + KC * R + KH * R + 4 * (D + 1)
  have hL₀ : 0 ≤ KL * R := mul_nonneg (zero_le_one.trans hKL) (zero_le_one.trans hR)
  have hC₀ : 0 ≤ KC * R := mul_nonneg (zero_le_one.trans hKC) (zero_le_one.trans hR)
  have hH₀ : 0 ≤ KH * R := mul_nonneg (zero_le_one.trans hKH) (zero_le_one.trans hR)
  have hD₀ : 0 ≤ 4 * (D + 1) := by
    dsimp only [D]
    positivity [zero_lt_one.trans_le hM, zero_lt_one.trans_le hR]
  have hK : 8 ≤ K := by dsimp only [K]; linarith only [hL₀, hC₀, hH₀, hD₀]
  let CN := (CJ * R) ^ 2 / Real.log 2
  let C := 1 + CN + CI / b₀ + CI / meanObservationTime
  let c := min (cI / B₁) (cI / (meanObservationTime * T₀))
  have hCN : 0 ≤ CN := div_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num))
  have hCV : 0 ≤ CI / b₀ := by positivity
  have hCQ : 0 ≤ CI / meanObservationTime := by positivity
  refine ⟨K, C, c, hK, by dsimp only [C]; linarith only [hCN, hCV, hCQ], ?_, ?_⟩
  · exact lt_min (div_pos hcI hB₁) (div_pos hcI (mul_pos hcβ (zero_lt_one.trans_le hT₀)))
  intro l' hlt' Ω' _ P' _ ξ' hξ' d v hw T hT hl' d' μ' hμ'
  have hTpos := zero_lt_one.trans_le hT.1
  let a := Real.sqrt T
  have ha₁ : 1 ≤ a := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT.1
  have ha := zero_lt_one.trans_le ha₁
  have hK' : 8 ≤ l'.toReal := hK.trans hl'
  have hl'₁ : 1 ≤ l' := by
    rw [← ENNReal.ofReal_toReal hlt'.ne, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hK'])
  have hd'₁ : d / a ≤ 1 := (div_le_iff₀ ha).2 (by simpa only [one_mul] using hw.d_le_one.trans ha₁)
  have hdl' : ENNReal.ofReal (d / a) ≤ l' :=
    ((ENNReal.ofReal_le_ofReal hd'₁).trans_eq ENNReal.ofReal_one).trans hl'₁
  let l := l' * ENNReal.ofReal a
  obtain ⟨μ, hμ, hμeq⟩ := stationary_exit_units η hlt' hw.d_pos hw.v_pos.le ha hdl' hμ'
  change IsStationaryLaw η d v l μ at hμ
  have hlt : l < ⊤ := ENNReal.mul_lt_top hlt' ENNReal.ofReal_lt_top
  have hlreal : l'.toReal ≤ l.toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]
    exact le_mul_of_one_le_right ENNReal.toReal_nonneg ha₁
  have hKl := hl'.trans hlreal
  have hl₈ : 8 ≤ l := by
    rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (hK.trans hKl)
  have hdl : ENNReal.ofReal d ≤ l := by
    refine ((ENNReal.ofReal_le_ofReal hw.d_le_one).trans_eq ENNReal.ofReal_one).trans ?_
    exact (by norm_num : (1 : ℝ≥0∞) ≤ 8).trans hl₈
  have hside : l' = l / ENNReal.ofReal a := by
    exact (ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).symm
  obtain ⟨Ωp, mp, Pp, ξp, hPp, hξp⟩ := StationaryProof.exists_regular ⊤ (by simp)
  let := mp
  let := hPp
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := StationaryProof.exists_regular l
    (zero_lt_one.trans_le ((by norm_num : (1 : ℝ≥0∞) ≤ 8).trans hl₈))
  let := mΩ
  let := hP
  let := hμ.1
  let A (s : ℝ) := twoEndedGrowthSize η d v Pp ξp s
  let r (s : ℝ) := growthRadius η d v Pp ξp s
  have hg (s : ℝ) (hs : s ∈ Icc 2 (2 * T₀)) : A s ≤ B ∧ 1 ≤ r s ∧ r s ≤ R :=
    hgrowth hξp hw s hs
  have h2T : T + T ∈ Icc 2 (2 * T₀) := ⟨by linarith only [hT.1], by linarith only [hT.2]⟩
  have hmaxT : max T 2 ∈ Icc 2 (2 * T₀) := ⟨le_max_right ..,
    max_le (by linarith only [hT.2, hT₀]) (by linarith only [hT₀])⟩
  have hperiod (s : ℝ) (hs : s ∈ Icc 2 (2 * T₀)) :
      KL * r s ≤ l.toReal ∧ KC * r s ≤ l.toReal ∧ KH * r s ≤ l.toReal := by
    have hr := (hg s hs).2.2
    have hL := mul_le_mul_of_nonneg_left hr (zero_le_one.trans hKL)
    have hC := mul_le_mul_of_nonneg_left hr (zero_le_one.trans hKC)
    have hH := mul_le_mul_of_nonneg_left hr (zero_le_one.trans hKH)
    dsimp only [K] at hKl
    exact ⟨by linarith only [hKl, hL, hC₀, hH₀, hD₀],
      by linarith only [hKl, hC, hL₀, hH₀, hD₀], by linarith only [hKl, hH, hL₀, hC₀, hD₀]⟩
  let Q := μ.prod P
  let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
  have hζ : IsRegularWhiteNoise l ζ Q := StationaryProof.product_noise hξ μ
  have hmap : Q.map (Prod.fst : Height × Ω → Height) = μ := measurePreserving_fst.map_eq
  have hind := StationaryProof.product_indep hξ μ (Ici (0 : ℝ) ×ˢ (univ : Set Plane))
  obtain ⟨hloc, hmoment⟩ := hloc l hl₈ hlt Ωp Pp ξp hξp _ Q ζ hζ d v hw μ hμ
    Prod.fst measurable_fst hmap hind
  obtain ⟨hCtime, hCpoint, _⟩ := hcontrast l hl₈ hlt Ωp Pp ξp hξp Ω P ξ hξ d v hw μ hμ T hT.1
    (hperiod _ hmaxT).2.1
  obtain ⟨ν, hν, hνeq, hS, htail⟩ := hloc T T hTpos.le hT.1
    (by simpa only [max_eq_left h2T.1] using (hperiod _ h2T).1) (0 : Plane)
  have htail' : sampledLaw η d v Q ζ (Icc 0 T) 0 (T + T) ν
      {q | ∃ s ∈ Icc 0 (T + T), D < ‖q.2 s‖} ≤ ENNReal.ofReal (1 / 2) := by
    have hh := htail M hM
    rw [max_eq_left h2T.1] at hh
    refine (measure_mono ?_).trans (hh.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro p hp
      obtain ⟨s, hs, hp⟩ := hp
      refine ⟨s, hs, ?_⟩
      rw [sub_zero]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hg _ h2T).2.2 (zero_le_one.trans hM)) hp
    · have hMp := zero_lt_one.trans_le hM
      rw [Real.rpow_neg hMp.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
        ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hMp)]
      dsimp only [M]
      nlinarith only [sq_nonneg CL]
  let F (t b : ℝ) (q : Height × Ω) := smoothedHeight b (flow η d v ζ 0 t q.1 q) 0
  have hdiff : MemLp (fun q => F T T q - smoothedHeight (T + T) q.1 0) 2 Q := by
    have ht := (hheight l hl₈ hlt Ωp Pp ξp hξp _ Q ζ hζ d v hw μ hμ
      Prod.fst measurable_fst hmap hind (0 : Plane)).2
    have hTmax : max T (max T 2) = max T 2 := max_eq_right (le_max_left ..)
    have h0max : max 0 (max (T + T) 2) = T + T := by rw [max_eq_left h2T.1, max_eq_right (add_nonneg hTpos.le hTpos.le)]
    have hTmem := (ht T T hTpos.le hT.1 (by rw [hTmax]; exact (hperiod _ hmaxT).2.2)).1
    have h0mem := (ht 0 (T + T) le_rfl (by linarith only [hT.1])
      (by rw [h0max]; exact (hperiod _ h2T).2.2)).1
    simp only [ENNReal.ofReal_ofNat] at hTmem h0mem
    simp only [flow_at_zero, mul_zero, sub_zero] at h0mem
    have h := (hTmem.sub h0mem).add (memLp_const (velocity η d v Pp ξp * T))
    refine (memLp_congr_ae (Eventually.of_forall fun q => ?_)).mp h
    change (F T T q - smoothedHeight 1 q.1 0 - velocity η d v Pp ξp * T) -
      (smoothedHeight (T + T) q.1 0 - smoothedHeight 1 q.1 0) + _ = _
    ring
  have hTT : T ∈ Icc (0 : ℝ) T := ⟨hTpos.le, le_rfl⟩
  have hDside : 4 * (D + 1) ≤ l.toReal := by
    dsimp only [K] at hKl
    linarith only [hKl, hL₀, hC₀, hH₀]
  have hdiag := hsignal hl₈ hlt hDside hξ hw hdl hμ hT.1 ((hCtime T hTT).1 0) hdiff
    ((hCtime T hTT).2 0).1 ⟨ν, hν, hνeq, hS, htail'⟩
  obtain ⟨_, hMom, hN, hκm, hκ₀, hκint, hNid, hVid, hQid⟩ :=
    strongMeasurementsInUnits η l l' hlt Ω P ξ hξ Ω' P' ξ' hξ' d v
      hw.d_pos hw.v_pos.le hdl μ hμ T hT.1 hside
  rw [hμeq] at hNid hVid hQid
  have hspreadLo := (spreadEqSmoothedHeightDifference η (d / a) v l'
    (div_pos hw.d_pos ha) hd'₁ hw.v_pos hl'₁ hlt' μ' hμ').2.2.2.2.2.2.2
  have hspreadHi : spread μ' ≤ CN := by
    rw [hNid]
    refine spread_integral_upper hT.1 (J := (CJ * R) ^ 2) ?_ hN
    intro s hs
    have hs₀ := zero_lt_one.trans_le hs.1
    have hTs : 1 ≤ T * s := one_le_mul_of_one_le_of_one_le hT.1 hs.1
    have hs' : max (T * s) 2 ∈ Icc 2 (2 * T₀) := ⟨le_max_right .., max_le
      ((mul_le_mul hT.2 hs.2 hs₀.le (zero_le_one.trans hT₀)).trans_eq (mul_comm _ _))
      (by linarith only [hT₀])⟩
    obtain ⟨hLp, hnorm⟩ := hmoment (T * s) hTs (hperiod _ hs').1
    simp only [ENNReal.ofReal_ofNat] at hLp hnorm
    exact secondMoment_bound (P := P) (mul_nonneg hCJ.le (zero_le_one.trans hR))
      (hMom s hs).2 (hMom s hs).1 hLp
      (hnorm.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hg _ hs').2.2 hCJ.le)))
  let κ (t : ℝ) (z : Plane) := stationaryMeanCovariance η d v μ P ξ (T * t) T 0 z
  have hA := (hg _ hmaxT).1
  have hA₀ : 0 ≤ A (max T 2) := zero_le_one.trans (one_le_twoEndedGrowthSize η v Pp d ξp _)
  have hU' : CC * A (max T 2) ^ 2 ≤ U :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA₀ hA 2) hCC.le
  have hcov (t : ℝ) (ht : t ∈ Icc 0 1) (z : Plane) :
      0 ≤ κ t z ∧ κ t z ≤ U * (1 + torusNorm l z / r (max T 2)) ^ (-(3 : ℝ)) := by
    have htt : T * t ∈ Icc 0 T :=
      ⟨mul_nonneg hTpos.le ht.1, mul_le_of_le_one_right hTpos.le ht.2⟩
    obtain ⟨_, hn, hu⟩ := (hCtime (T * t) htt).2 z
    have hr := zero_lt_one.trans_le (hg _ hmaxT).2.1
    have hz : 0 ≤ torusNorm l z := Metric.infDist_nonneg
    exact ⟨hn, hu.trans (mul_le_mul_of_nonneg_right hU' (Real.rpow_nonneg (by positivity) _))⟩
  have hκdiag : m ≤ κ 1 0 := by simpa only [κ, mul_one] using hdiag
  have hκinc (z : Plane) : κ 1 0 - κ 1 z ≤ U * ‖z‖ ^ 2 := by
    have hr : 1 ≤ r (max T 2) ^ 2 := one_le_pow₀ (hg _ hmaxT).2.1
    exact (by simpa only [κ, mul_one] using hCpoint z :
      κ 1 0 - κ 1 z ≤ CC * A (max T 2) ^ 2 * ‖z‖ ^ 2 / r (max T 2) ^ 2).trans
      ((div_le_self (by positivity) hr).trans (mul_le_mul_of_nonneg_right hU' (sq_nonneg _)))
  obtain ⟨hIpoint, hIspace⟩ := hint hlt (hK.trans hKl) _ (hg _ hmaxT).2 κ hκm hκ₀ hκint
    hcov hκdiag hκinc
  obtain ⟨_, hbn₀, hbn₁⟩ := hb (d / a) l' (div_pos hw.d_pos ha) hd'₁ hl'₁ hlt'
  rw [hVid, hQid]
  have hV := ratio_bounds (q := pointVarianceNormalization η (d / a) l') (q₁ := B₁)
    hcI hb₀ hIpoint ⟨hbn₀, hbn₁.trans (le_max_right 1 b₁)⟩
  have hQ := ratio_bounds (q := meanObservationTime * T) (q₁ := meanObservationTime * T₀)
    hcI hcβ hIspace
    ⟨by simpa only [mul_one] using mul_le_mul_of_nonneg_left hT.1 hcβ.le,
      mul_le_mul_of_nonneg_left hT.2 hcβ.le⟩
  exact ⟨⟨hspreadLo, hspreadHi.trans (by dsimp only [C]; linarith only [hCV, hCQ])⟩,
    ⟨(min_le_left ..).trans hV.1, hV.2.trans (by dsimp only [C]; linarith only [hCN, hCQ])⟩,
    ⟨(min_le_right ..).trans hQ.1, hQ.2.trans (by dsimp only [C]; linarith only [hCN, hCV])⟩⟩

end KPZ
