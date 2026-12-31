module

public import KPZ.Statements.Sec10.Radii
public import KPZ.Proofs.Strong.Measurements.Integrals
import KPZ.Proofs.Strong.Measurements.Units
import KPZ.Proofs.Strong.Measurements.Cell
import KPZ.Proofs.Sec10.BoundedRadii.Scale
import KPZ.Proofs.Sec10.BoundedRadii.Signal
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance
import KPZ.Proofs.Closed.StationaryHeightBounds
import KPZ.Proofs.Closed.StationaryCovarianceContrast
import KPZ.Proofs.Sec10.Localisation
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Sanity

/-!
# The variance and the noise at radii of order one, at each observation time

Paper 2, proof of Lemma 7.11 (`l.short`, `paper-strong/sections/07-measurements.tex:622–686`),
Steps 1–4 for `V_R` and `Q_R`: the upper bounds from the input bounds (Lemma 4.7, through
Proposition 7.9 in the Lean), the lower bound on `κ_T(0)` from the test of Lemma 5.15, and the lower
bound on `Q_R` from `κ_T ≥ κ_T(0) − C|y|²`. Here this is done for the mean conditional variances at
every observation time `t ∈ [0,1]` (upper bounds) and at `t = 1` (lower bounds), in units of the
radius. The setting and the test are copied from the proof of Lemma 10.10 of the original paper
(`Proofs/Sec10/BoundedRadii.lean`); the diffusivity `N_R` does not depend on the observation time
and is taken from `KPZ.boundedStrongRadiusMeasurements`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Strong.MeasurementsProof

open KPZ.Foundations KPZ.BoundedRadiiProof

private theorem flow_at_zero {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (h : Height) (ω : Ω) :
    flow η d v ξ 0 0 h ω = h := by
  unfold flow
  have he : evolve η d v ξ 0 0 h ω = h := by
    funext x
    rw [evolve, ite_eq_right (lt_irrefl (0 : ℝ))]
  rw [he]
  exact ContinuousMap.ext fun x => congrFun (toHeight_of_continuous h.continuous) x

/-- The last step of the proof: the bounds for the two integrals from the covariance bounds. -/
private theorem bounded_finish {T T₀ U R r m ρ : ℝ} {l : ℝ≥0∞} (hT1 : 1 ≤ T) (hTT₀ : T ≤ T₀)
    (hl : 0 < l) (hlt : l < ⊤) (hfit : 2 * (ρ * 1) ≤ l.toReal) (hU : 0 < U) (hr : 1 ≤ r)
    (hrR : r ≤ R) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hρU : U * ρ ≤ m / 2)
    (hdm : 0 ≤ LargeRadiiProof.decayMass)
    {κ : ℝ → Plane → ℝ} (hκm : Measurable (Function.uncurry κ))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, 0 ≤ κ t z ∧ κ t z ≤ U * (1 + torusNorm l z / r) ^ (-(3 : ℝ)))
    (hdiag : m ≤ κ 1 0) (hinc : ∀ z, κ 1 0 - κ 1 z ≤ U * ‖z‖ ^ 2)
    {X Y : ℝ → ℝ} (hX : ∀ t, 0 ≤ t → X t = κ t 0)
    (hY : ∀ t, 0 ≤ t → Y t = T⁻¹ * ∫ z in cell l, κ t z) :
    (∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧ ∀ t, 0 ≤ t → X t = f t ∧ Y t = g t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, X t ∈ Icc 0 (max U (U * (R ^ 2 * LargeRadiiProof.decayMass))) ∧
        Y t ∈ Icc 0 (max U (U * (R ^ 2 * LargeRadiiProof.decayMass)))) ∧
      min m (Real.pi * ρ ^ 2 * (m / 2) / T₀) ≤ X 1 ∧
      min m (Real.pi * ρ ^ 2 * (m / 2) / T₀) ≤ Y 1 := by
  have hT : 0 < T := zero_lt_one.trans_le hT1
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hκt (t : ℝ) : Measurable (κ t) := hκm.of_uncurry_left
  have hgm : Measurable (fun t => T⁻¹ * ∫ z in cell l, κ t z) := by
    have h := hκm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cell l))
    exact h.measurable.const_mul _
  have hupper (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := cell_upper hl hlt hr₀ hU.le (hκt t) (hu t ht)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hdisk (z : Plane) (hz : ‖z‖ ≤ ρ * 1) : m / 2 ≤ κ 1 z := by
    rw [mul_one] at hz
    have hn₂ : ‖z‖ ^ 2 ≤ ρ :=
      (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (by
        rw [sq]
        exact mul_le_of_le_one_right hρ.le hρ₁)
    have hh' := mul_le_mul_of_nonneg_left hn₂ hU.le
    linarith only [hρU, hh', hdiag, hinc z]
  have hcellLow := cell_lower hl hlt zero_lt_one hρ hfit (hupper 1 h1).2.1
    (fun z => (hu 1 h1 z).1) hdisk
  have hR2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr₀.le hrR 2
  have hTinv : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
  refine ⟨⟨fun t => κ t 0, fun t => T⁻¹ * ∫ z in cell l, κ t z, hκm.of_uncurry_right, hgm,
    fun t ht => ⟨hX t ht, hY t ht⟩⟩, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨h0, h0'⟩, -, hc, hc'⟩ := hupper t ht
    rw [hX t ht.1, hY t ht.1]
    refine ⟨⟨h0, h0'.trans (le_max_left _ _)⟩, mul_nonneg (inv_nonneg.mpr hT.le) hc, ?_⟩
    calc
      T⁻¹ * (∫ z in cell l, κ t z) ≤ T⁻¹ * (U * (r ^ 2 * LargeRadiiProof.decayMass)) :=
        mul_le_mul_of_nonneg_left hc' (inv_nonneg.mpr hT.le)
      _ ≤ 1 * (U * (R ^ 2 * LargeRadiiProof.decayMass)) := by
        apply mul_le_mul hTinv _ (by positivity) zero_le_one
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR2 hdm) hU.le
      _ ≤ _ := by rw [one_mul]; exact le_max_right _ _
  · rw [hX 1 zero_le_one]
    exact (min_le_left _ _).trans hdiag
  · rw [hY 1 zero_le_one]
    refine (min_le_right _ _).trans ?_
    have hm : 0 < m := by linarith only [mul_pos hU hρ, hρU]
    have hpos : 0 ≤ Real.pi * ρ ^ 2 * (m / 2) := by positivity
    calc
      Real.pi * ρ ^ 2 * (m / 2) / T₀ ≤ Real.pi * ρ ^ 2 * (m / 2) / T :=
        div_le_div_of_nonneg_left hpos hT hTT₀
      _ = T⁻¹ * (Real.pi * (ρ * 1) ^ 2 * (m / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcellLow (inv_nonneg.mpr hT.le)

/-- The bounds at radii of order one for the mean conditional variances, at each observation
time. -/
public theorem bounded_core (η : Mollifier) (Cw T₀ : ℝ) (hw₁ : 1 ≤ Cw) (hT₀ : 1 ≤ T₀) :
    ∃ K a b : ℝ, 8 ≤ K ∧ 0 < a ∧ 0 ≤ b ∧
    ∀ (l' : ℝ≥0∞), l' < ⊤ →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (ξ' : NoiseSpace l' → Ω' → ℝ), IsRegularWhiteNoise l' ξ' P' →
    ∀ (d v : ℝ), TwoSidedWindow Cw d v →
    ∀ T : ℝ, T ∈ Set.Icc 1 T₀ → K ≤ l'.toReal →
    ∀ μ' : Measure Height, IsStationaryLaw η (d / Real.sqrt T) v l' μ' →
      (∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧ ∀ t, 0 ≤ t →
        pointIntegral η (d / Real.sqrt T) v μ' P' ξ' t = f t ∧
        cellIntegral η (d / Real.sqrt T) v μ' P' ξ' t = g t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        pointIntegral η (d / Real.sqrt T) v μ' P' ξ' t ∈ Icc 0 b ∧
        cellIntegral η (d / Real.sqrt T) v μ' P' ξ' t ∈ Icc 0 b) ∧
      a ≤ pointIntegral η (d / Real.sqrt T) v μ' P' ξ' 1 ∧
      a ≤ cellIntegral η (d / Real.sqrt T) v μ' P' ξ' 1 := by
  obtain ⟨B, R, hB, hR, hgrowth⟩ := bounded_growth η Cw T₀ hw₁ hT₀
  obtain ⟨KL, hKL, hloc⟩ := stationaryPathLocalisation η Cw hw₁
  obtain ⟨CL, hCL, hloc⟩ := hloc 2 (by norm_num)
  obtain ⟨CJ, hCJ, hloc⟩ := hloc 2 (by norm_num)
  obtain ⟨KC, _, _, hKC, _, _, _, hcontrast⟩ := stationaryCovarianceContrast η Cw hw₁
  obtain ⟨CC, hCC, hcontrast⟩ := hcontrast 3 (by norm_num)
  obtain ⟨KH, hKH, hheight⟩ := stationaryHeightBounds η Cw hw₁
  obtain ⟨_, _, hheight⟩ := hheight 2 (by norm_num)
  let M := 1 + 2 * CL
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [hCL]
  let D := M * R
  let U := CC * B ^ 2
  have hU : 0 < U := by positivity [zero_lt_one.trans_le hB]
  obtain ⟨m, hm, hsignal⟩ := covariance_signal η Cw D hw₁
  let ρ := min 1 (m / (2 * U))
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have hρ₁ : ρ ≤ 1 := min_le_left ..
  let K := 8 + KL * R + KC * R + KH * R + 4 * (D + 1)
  have hL₀ : 0 ≤ KL * R := mul_nonneg (zero_le_one.trans hKL) (zero_le_one.trans hR)
  have hC₀ : 0 ≤ KC * R := mul_nonneg (zero_le_one.trans hKC) (zero_le_one.trans hR)
  have hH₀ : 0 ≤ KH * R := mul_nonneg (zero_le_one.trans hKH) (zero_le_one.trans hR)
  have hD₀ : 0 ≤ 4 * (D + 1) := by
    dsimp only [D]
    positivity [zero_lt_one.trans_le hM, zero_lt_one.trans_le hR]
  have hK : 8 ≤ K := by dsimp only [K]; linarith only [hL₀, hC₀, hH₀, hD₀]
  let a := min m (Real.pi * ρ ^ 2 * (m / 2) / T₀)
  let b := max U (U * (R ^ 2 * LargeRadiiProof.decayMass))
  have hdm : 0 ≤ LargeRadiiProof.decayMass :=
    integral_nonneg fun z => Real.rpow_nonneg (by positivity) _
  refine ⟨K, a, b, hK, lt_min hm (by positivity [zero_lt_one.trans_le hT₀]),
    hU.le.trans (le_max_left _ _), ?_⟩
  intro l' hlt' Ω' _ P' _ ξ' hξ' d v hw T hT hl' μ' hμ'
  have hTpos := zero_lt_one.trans_le hT.1
  let a' := Real.sqrt T
  have ha₁ : 1 ≤ a' := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT.1
  have ha := zero_lt_one.trans_le ha₁
  have haT : a' ^ 2 = T := Real.sq_sqrt hTpos.le
  have hK' : 8 ≤ l'.toReal := hK.trans hl'
  have hl'₁ : 1 ≤ l' := by
    rw [← ENNReal.ofReal_toReal hlt'.ne, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hK'])
  have hd'₁ : d / a' ≤ 1 :=
    (div_le_iff₀ ha).2 (by simpa only [one_mul] using hw.d_le_one.trans ha₁)
  have hdl' : ENNReal.ofReal (d / a') ≤ l' :=
    ((ENNReal.ofReal_le_ofReal hd'₁).trans_eq ENNReal.ofReal_one).trans hl'₁
  let l := l' * ENNReal.ofReal a'
  obtain ⟨μ, hμ, hμeq⟩ := stationary_exit_units η hlt' hw.d_pos hw.v_pos.le ha hdl' hμ'
  change IsStationaryLaw η d v l μ at hμ
  have hlt : l < ⊤ := ENNReal.mul_lt_top hlt' ENNReal.ofReal_lt_top
  have hlEq : l.toReal = l'.toReal * a' := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]
  have hlreal : l'.toReal ≤ l.toReal := by
    rw [hlEq]
    exact le_mul_of_one_le_right ENNReal.toReal_nonneg ha₁
  have hKl := hl'.trans hlreal
  have hl₈ : 8 ≤ l := by
    rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (hK.trans hKl)
  have hlPos : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le hl₈
  have hdl : ENNReal.ofReal d ≤ l := by
    refine ((ENNReal.ofReal_le_ofReal hw.d_le_one).trans_eq ENNReal.ofReal_one).trans ?_
    exact (by norm_num : (1 : ℝ≥0∞) ≤ 8).trans hl₈
  have hside : l' = l / ENNReal.ofReal a' := by
    exact (ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).symm
  obtain ⟨Ωp, mp, Pp, ξp, hPp, hξp⟩ := StationaryProof.exists_regular ⊤ (by simp)
  let := mp
  let := hPp
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := StationaryProof.exists_regular l hlPos
  let := mΩ
  let := hP
  let := hμ.1
  let r (s : ℝ) := growthRadius η d v Pp ξp s
  have hg (s : ℝ) (hs : s ∈ Icc 2 (2 * T₀)) :
      twoEndedGrowthSize η d v Pp ξp s ≤ B ∧ 1 ≤ r s ∧ r s ≤ R :=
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
  obtain ⟨hloc, -⟩ := hloc l hl₈ hlt Ωp Pp ξp hξp _ Q ζ hζ d v hw μ hμ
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
    have h0max : max 0 (max (T + T) 2) = T + T := by
      rw [max_eq_left h2T.1, max_eq_right (add_nonneg hTpos.le hTpos.le)]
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
  let κ (t : ℝ) (z : Plane) := stationaryMeanCovariance η d v μ P ξ (T * t) T 0 z
  have hκjoint := MeasurementReduction.measurable_stationary_covariance (η := η) hw.d_pos
    hw.v_pos.le hdl hξ μ T
  have hj : Measurable (fun p : ℝ × Plane => (T * p.1, (0 : Plane), p.2)) :=
    (measurable_const.mul measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  have hκt' := hκjoint.comp hj
  have hκm : Measurable (Function.uncurry κ) := hκt'
  have hA := (hg _ hmaxT).1
  have hA₀ : 0 ≤ twoEndedGrowthSize η d v Pp ξp (max T 2) :=
    zero_le_one.trans (one_le_twoEndedGrowthSize η v Pp d ξp _)
  have hU' : CC * twoEndedGrowthSize η d v Pp ξp (max T 2) ^ 2 ≤ U :=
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
      κ 1 0 - κ 1 z ≤ CC * twoEndedGrowthSize η d v Pp ξp (max T 2) ^ 2 * ‖z‖ ^ 2 /
        r (max T 2) ^ 2).trans
      ((div_le_self (by positivity) hr).trans (mul_le_mul_of_nonneg_right hU' (sq_nonneg _)))
  have hμeq' : (μ.map fun h : Height => h.comp ⟨fun x => Real.sqrt T • x, by fun_prop⟩) = μ' :=
    hμeq
  have hX (t : ℝ) (ht : 0 ≤ t) : pointIntegral η (d / Real.sqrt T) v μ' P' ξ' t = κ t 0 := by
    have h := point_integral_units hw.d_pos hw.v_pos.le hdl hlt hξ hξ' hμ hTpos hside ht
    rw [hμeq'] at h
    exact h
  have hY (t : ℝ) (ht : 0 ≤ t) :
      cellIntegral η (d / Real.sqrt T) v μ' P' ξ' t = T⁻¹ * ∫ z in cell l, κ t z := by
    have h := cell_integral_units hw.d_pos hw.v_pos.le hdl hlt hξ hξ' hμ hTpos hside ht
    rw [hμeq'] at h
    unfold cellIntegral
    rw [h, hlEq, ← mul_assoc, mul_pow, haT]
    have hl'pos : 0 < l'.toReal := by linarith only [hK']
    congr 1
    field_simp
  have hρU : U * ρ ≤ m / 2 := by
    calc
      U * ρ ≤ U * (m / (2 * U)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hU.le
      _ = m / 2 := by field_simp
  exact bounded_finish hT.1 hT.2 hlPos hlt (by linarith only [hρ₁, hK, hKl]) hU
    (hg _ hmaxT).2.1 (hg _ hmaxT).2.2 hρ hρ₁ hρU hdm hκm hcov hκdiag hκinc hX hY

end KPZ.Strong.MeasurementsProof
