module

public import KPZ.Statements.Sec10.Radii
public import KPZ.Statements.Sec10.Contrast
public import KPZ.Statements.Sec10.Localisation
import KPZ.Proofs.Sec10.LargeRadii.Covariance
import KPZ.Proofs.Sec10.LargeRadii.Spread
import KPZ.Proofs.Sec10.MeasurementReduction.StrongUnits
import KPZ.Proofs.Sec10.MeasurementReduction.PointNormalization
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Sanity

/-! Proposition 10.9, the three measurements at large strong radii. -/

open MeasureTheory Set KPZ.Foundations
open scoped ENNReal

namespace KPZ

private noncomputable def dilateHeight (a : ℝ) (h : Height) : Height :=
  h.comp ⟨fun x => a • x, by fun_prop⟩

private theorem dilate_cancel {a : ℝ} (ha : 0 < a) (μ : Measure Height) :
    (μ.map (dilateHeight a⁻¹)).map (dilateHeight a) = μ := by
  have hm (b : ℝ) : Measurable (dilateHeight b) :=
    (ContinuousMap.continuous_precomp _).measurable
  rw [Measure.map_map (hm _) (hm _)]
  have he : dilateHeight a ∘ dilateHeight a⁻¹ = id := by
    funext h
    ext x
    change h (a⁻¹ • (a • x)) = h x
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  rw [he, Measure.map_id]

private theorem ratio_bounds {m D a b : ℝ} (hD : 0 < D)
    (hl : a * D ≤ m) (hu : m ≤ b * D) : m / D ∈ Icc a b :=
  ⟨(le_div_iff₀ hD).mpr hl, (div_le_iff₀ hD).mpr hu⟩

private theorem widen_bounds {m a b C : ℝ} (ha : 0 < a)
    (hC : a⁻¹ ≤ C) (hb : b ≤ C) (hm : m ∈ Icc a b) : m ∈ Icc C⁻¹ C :=
  ⟨(inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr ha) hC) ha).2 hC |>.trans hm.1,
    hm.2.trans hb⟩

/-- The uniform large-radius estimates of Proposition 10.9. -/
public theorem largeStrongRadiusMeasurements_of (h1 : StationaryPathLocalisation.Stmt)
    (h2 : MaximiserMeanSpread.Stmt) (h3 : StationaryCovarianceContrast.Stmt) :
    LargeStrongRadiusMeasurements.Stmt := by
  intro η Cw hCw
  obtain ⟨K₁, hK₁, loc⟩ := h1 η Cw hCw
  obtain ⟨_, _, loc⟩ := loc 2 (by norm_num)
  obtain ⟨J, hJ, loc⟩ := loc 2 (by norm_num)
  obtain ⟨K₂, T₂, c₂, hK₂, hT₂, hc₂, meanSpread⟩ := h2 η Cw hCw
  obtain ⟨K₃, T₃, c₃, hK₃, _, hc₃, hc₃small, contrast⟩ := h3 η Cw hCw
  obtain ⟨B₃, hB₃, contrast⟩ := contrast 3 (by norm_num)
  obtain ⟨γ, G, _, growthUpper⟩ := growthUpperBound η Cw hCw
  obtain ⟨δ, g, _, hδ, _, hg, _, growthLower⟩ := sizeGrows η Cw hCw
  obtain ⟨b₀, b₁, hb₀, normBounds⟩ := pointVarianceNormalizationBounds η
  have hβ : 0 < meanObservationTime := observationTimeLawFacts.2.2.2.2
  let U := max 1 (G * (2 : ℝ) ^ max γ 0)
  let B := 2 * U
  have hU : 1 ≤ U := le_max_left _ _
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hU]
  let K' := max 8 (max K₁ (max K₂ K₃))
  let K := K' * B
  have h8 : 8 ≤ K' := le_max_left _ _
  have hK' : 0 ≤ K' := by linarith only [h8]
  have hK : 8 ≤ K := h8.trans (le_mul_of_one_le_right hK' hB)
  have hK₁' : K₁ ≤ K' := (le_max_left K₁ _).trans (le_max_right 8 _)
  have hK₂' : K₂ ≤ K' := (le_max_left K₂ _).trans ((le_max_right K₁ _).trans (le_max_right 8 _))
  have hK₃' : K₃ ≤ K' := (le_max_right K₂ _).trans ((le_max_right K₁ _).trans (le_max_right 8 _))
  let aN := c₂ ^ 2 * g / 2
  let bN := J ^ 2 * U / 2
  let aV := Real.exp (-1) * c₃ / b₁
  let bV := B₃ / b₀
  let aQ := Real.exp (-1) * (Real.pi * c₃ ^ 3) / meanObservationTime
  let bQ := B₃ * LargeRadiiProof.decayMass / meanObservationTime
  let C := max 1 (max aN⁻¹ (max bN (max aV⁻¹ (max bV (max aQ⁻¹ bQ)))))
  refine ⟨K, C, max T₂ T₃, hK, le_max_left _ _, hT₂.trans (le_max_left _ _), ?_⟩
  intro l hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw T hT₀ hperiod
  let A (t : ℝ) := twoEndedGrowthSize η d v P ξ t
  let r (t : ℝ) := growthRadius η d v P ξ t
  let σ := Real.sqrt T
  have hT₂' : T₂ ≤ T := (le_max_left _ _).trans hT₀
  have hT₃' : T₃ ≤ T := (le_max_right _ _).trans hT₀
  have hT : 2 ≤ T := hT₂.trans hT₂'
  have hTpos : 0 < T := by linarith only [hT]
  have hσ : 0 < σ := Real.sqrt_pos.2 hTpos
  have hσone : 1 ≤ σ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith only [hT])
  have hAone (t : ℝ) : 1 ≤ A t := one_le_twoEndedGrowthSize η v P d ξ t
  have hA (t : ℝ) : 0 < A t := zero_lt_one.trans_le (hAone t)
  have hrsq (t : ℝ) (ht : 0 ≤ t) : r t ^ 2 = t * A t :=
    Real.sq_sqrt (mul_nonneg ht (hA t).le)
  have hrnonneg (t : ℝ) : 0 ≤ r t := Real.sqrt_nonneg _
  have hσr : σ ≤ r T := Real.sqrt_le_sqrt (le_mul_of_one_le_right hTpos.le (hAone T))
  have hr : 0 < r T := hσ.trans_le hσr
  have hL : 8 ≤ l.toReal := by
    have hh := (mul_le_mul hK hσr hσ.le ((by norm_num : (0 : ℝ) ≤ 8).trans hK)).trans hperiod
    exact (le_of_mul_le_mul_right hh hσ)
  have hlPos : 0 < l.toReal := by linarith only [hL]
  have hl (n : ℝ) (h : n ≤ l.toReal) : ENNReal.ofReal n ≤ l := by
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_le_ofReal h
  have hlOne : 1 ≤ l := by simpa using hl 1 (by linarith only [hL])
  let le' := l * ENNReal.ofReal σ
  have hleFin : le' < ⊤ := ENNReal.mul_lt_top hlt ENNReal.ofReal_lt_top
  have hleReal : le'.toReal = l.toReal * σ := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hσ.le]
  have hle8real : 8 ≤ le'.toReal := by
    rw [hleReal]
    exact hL.trans (le_mul_of_one_le_right hlPos.le hσone)
  have hle8 : 8 ≤ le' := by
    rw [← ENNReal.ofReal_toReal hleFin.ne]
    simpa using ENNReal.ofReal_le_ofReal hle8real
  have hlePos : 0 < le' := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le hle8
  have hde : ENNReal.ofReal d ≤ le' := by
    rw [← ENNReal.ofReal_toReal hleFin.ne]
    exact ENNReal.ofReal_le_ofReal (hw.d_le_one.trans (by linarith only [hle8real]))
  have hdσ : d / σ ≤ 1 := (div_le_iff₀ hσ).mpr (by simpa only [one_mul] using hw.d_le_one.trans hσone)
  have hde' : ENNReal.ofReal (d / σ) ≤ l :=
    (ENNReal.ofReal_le_ofReal hdσ).trans (by simpa using hlOne)
  have hperiod' : K * r T ≤ le'.toReal := by rwa [hleReal]
  have hUpper s (hs : s ∈ Icc (1 : ℝ) 2) : A (T * s) ≤ U * A T := by
    have ht : T ≤ T * s := le_mul_of_one_le_right hTpos.le hs.1
    have hG := growthUpper Ω P ξ hξ d v hw T (T * s) hT ht
    change A (T * s) / A T ≤ G * ((T * s) / T) ^ γ at hG
    rw [show T * s / T = s by field_simp] at hG
    have hGpos : 0 < G :=
      pos_of_mul_pos_left ((div_pos (hA _) (hA _)).trans_le hG) (Real.rpow_nonneg (by linarith only [hs.1]) _)
    have hpow : s ^ γ ≤ (2 : ℝ) ^ max γ 0 :=
      (Real.rpow_le_rpow_of_exponent_le hs.1 (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by linarith only [hs.1]) hs.2 (le_max_right _ _))
    exact (div_le_iff₀ (hA T)).mp
      (hG.trans ((mul_le_mul_of_nonneg_left hpow hGpos.le).trans (le_max_right _ _)))
  have hLower s (hs : s ∈ Icc (1 : ℝ) 2) : g * A T ≤ A (T * s) := by
    have ht : T ≤ T * s := le_mul_of_one_le_right hTpos.le hs.1
    have hgrowth := (growthLower Ω P ξ hξ d v hw T (T * s) hT ht).1
    change g * ((T * s) / T) ^ δ ≤ A (T * s) / A T at hgrowth
    rw [show T * s / T = s by field_simp] at hgrowth
    exact (le_div_iff₀ (hA T)).mp ((le_mul_of_one_le_right hg.le (Real.one_le_rpow hs.1 hδ.le)).trans hgrowth)
  have hRad s (hs : s ∈ Icc (1 : ℝ) 2) : r (T * s) ≤ B * r T := by
    have hspos : 0 < s := zero_lt_one.trans_le hs.1
    have ht := mul_pos hTpos hspos
    have hq : r (T * s) ^ 2 ≤ (B * r T) ^ 2 := by
      rw [hrsq _ ht.le, mul_pow, hrsq _ hTpos.le]
      have hBsq : 2 * U ≤ B ^ 2 := by
        dsimp [B]
        nlinarith only [hU, mul_nonneg (show 0 ≤ U by linarith only [hU]) (sub_nonneg.mpr hU)]
      calc
        T * s * A (T * s) ≤ (T * 2) * (U * A T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs.2 hTpos.le) (hUpper s hs)
            (hA _).le (by positivity)
        _ = (2 * U) * (T * A T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hBsq (mul_nonneg hTpos.le (hA T).le)
    exact (pow_le_pow_iff_left₀ (hrnonneg _) (mul_nonneg (zero_le_one.trans hB) hr.le)
      (by decide : (2 : ℕ) ≠ 0)).mp hq
  have hper s (hs : s ∈ Icc (1 : ℝ) 2) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ K') :
      k * r (T * s) ≤ le'.toReal := by
    calc
      _ ≤ K' * (B * r T) := mul_le_mul hk' (hRad s hs) (hrnonneg _) hK'
      _ = K * r T := by unfold K; ring
      _ ≤ _ := hperiod'
  have hper₃ : K₃ * r T ≤ le'.toReal := by
    simpa only [mul_one] using hper 1 ⟨le_rfl, by norm_num⟩ (zero_le_one.trans hK₃) hK₃'
  dsimp only
  intro μ hμ
  let ν := μ.map (dilateHeight σ⁻¹)
  have hsideBack : l / ENNReal.ofReal σ⁻¹ = le' := by
    rw [ENNReal.ofReal_inv_of_pos hσ, div_eq_mul_inv, inv_inv]
  have hside : l = le' / ENNReal.ofReal σ := by
    symm
    exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hσ).ne' ENNReal.ofReal_ne_top
  have hν : IsStationaryLaw η d v le' ν := by
    have hh := stationaryUnits η (d / σ) v l (div_pos hw.d_pos hσ)
      hw.v_pos.le hde' hlt μ hμ σ⁻¹ (inv_pos.mpr hσ)
    rw [hsideBack, div_inv_eq_mul, div_mul_cancel₀ _ hσ.ne'] at hh
    exact hh
  obtain ⟨Ωe, mΩe, Pe, ξe, hPe, hξe⟩ := StationaryProof.exists_regular le' hlePos
  let := mΩe
  let := hPe
  let := hν.1
  let κ (t : ℝ) (z : Plane) := stationaryMeanCovariance η d v ν Pe ξe (T * t) T 0 z
  let N (s : ℝ) := (∫ h, ∫ x, ‖x‖ ^ 2 / (2 * T * s) ∂maximiser (T * s) h 0 ∂ν) / s
  have hunits := strongMeasurementsInUnits η le' l hleFin Ωe Pe ξe hξe Ωl Pl ξl hξl
    d v hw.d_pos hw.v_pos.le hde ν hν T (by linarith only [hT]) hside
  change _ ∧ _ ∧ IntervalIntegrable N volume 1 2 ∧ Measurable (Function.uncurry κ) ∧
    Integrable (fun t => κ t 0) observationTimeLaw ∧
    Integrable (Function.uncurry κ) (observationTimeLaw.prod (volume.restrict (cell le'))) ∧
    spread (ν.map (dilateHeight σ)) = _ ∧
    pointVariance η (d / σ) v (ν.map (dilateHeight σ)) Pl ξl = _ ∧
    measuredNoise η (d / σ) v (ν.map (dilateHeight σ)) Pl ξl = _ at hunits
  rw [show ν.map (dilateHeight σ) = μ from dilate_cancel hσ μ] at hunits
  obtain ⟨_, hmom, hN, hκ, hi₀, hi, eN, eV, eQ⟩ := hunits
  have hprod := StationaryProof.product_noise hξe ν
  have hmap : (ν.prod Pe).map Prod.fst = ν := measurePreserving_fst.map_eq
  have hind := StationaryProof.product_indep hξe ν (Ici 0 ×ˢ univ)
  have hloc := (loc le' hle8 hleFin Ω P ξ hξ (Height × Ωe) (ν.prod Pe) _ hprod d v hw
    ν hν Prod.fst measurable_fst hmap hind).2
  have hNavg : aN * A T ≤ spread μ ∧ spread μ ≤ bN * A T := by
    rw [eN]
    apply LargeRadiiProof.logarithmic_average hN
    intro s hs
    have hspos := zero_lt_one.trans_le hs.1
    have hTs := mul_pos hTpos hspos
    have hTTs := le_mul_of_one_le_right hTpos.le hs.1
    have h2Ts := hT.trans hTTs
    obtain ⟨hsq, hint⟩ := hmom s hs
    obtain ⟨hid, hmean, hmeanle⟩ :=
      meanSpread le' hle8 hleFin Ω P ξ hξ d v hw ν hν (T * s)
        (hT₂'.trans hTTs) (hper s hs (zero_le_one.trans hK₂) hK₂')
    obtain ⟨hZ, hZle⟩ := hloc (T * s) (by linarith only [h2Ts])
      (by simpa only [max_eq_left h2Ts] using hper s hs (zero_le_one.trans hK₁) hK₁')
    simp only [max_eq_left h2Ts] at hZle
    have hLo := LargeRadiiProof.secondMoment_lower hν hlePos hleFin hTs
      (mul_nonneg hc₂.le (hrnonneg _)) hid hsq hint hmean hmeanle
    have hHi := LargeRadiiProof.secondMoment_upper measurable_fst hmap
      (mul_nonneg hJ.le (hrnonneg _)) hsq hint hZ hZle
    change (c₂ * r (T * s)) ^ 2 ≤ ∫ h, LargeRadiiProof.secondMoment (T * s) h ∂ν at hLo
    change (∫ h, LargeRadiiProof.secondMoment (T * s) h ∂ν) ≤ (J * r (T * s)) ^ 2 at hHi
    have hrTs : r (T * s) ^ 2 = T * s * A (T * s) := hrsq _ hTs.le
    rw [mul_pow, hrTs] at hLo hHi
    have he : N s = ((∫ h, LargeRadiiProof.secondMoment (T * s) h ∂ν) / (2 * T * s)) / s := by
      unfold N LargeRadiiProof.secondMoment
      simp_rw [integral_div]
    rw [he]
    constructor
    · apply div_le_div_of_nonneg_right _ hspos.le
      apply (le_div_iff₀ (by positivity : 0 < 2 * T * s)).mpr
      calc
        aN * A T * (2 * T * s) = (c₂ ^ 2 * (T * s)) * (g * A T) := by dsimp [aN]; ring
        _ ≤ (c₂ ^ 2 * (T * s)) * A (T * s) :=
          mul_le_mul_of_nonneg_left (hLower s hs) (mul_nonneg (sq_nonneg _) hTs.le)
        _ ≤ _ := by simpa only [mul_assoc] using hLo
    · apply div_le_div_of_nonneg_right _ hspos.le
      apply (div_le_iff₀ (by positivity : 0 < 2 * T * s)).mpr
      calc
        _ ≤ (J ^ 2 * (T * s)) * A (T * s) := by simpa only [mul_assoc] using hHi
        _ ≤ (J ^ 2 * (T * s)) * (U * A T) :=
          mul_le_mul_of_nonneg_left (hUpper s hs) (mul_nonneg (sq_nonneg _) hTs.le)
        _ = bN * A T * (2 * T * s) := by dsimp [bN]; ring
  have hNbounds := ratio_bounds (hA T) hNavg.1 hNavg.2
  have hcdata := contrast le' hle8 hleFin Ω P ξ hξ Ωe Pe ξe hξe d v hw ν hν
    T (by linarith only [hT]) (by simpa only [max_eq_left hT] using hper₃)
  simp only [max_eq_left hT] at hcdata
  have hfit : 2 * (c₃ * r T) ≤ le'.toReal := by
    calc
      _ = (2 * c₃) * r T := by ring
      _ ≤ K * r T := mul_le_mul_of_nonneg_right (by linarith only [hc₃small, hK]) hr.le
      _ ≤ _ := hperiod'
  have hcint := LargeRadiiProof.covariance_integrals hlePos hleFin hr hc₃ hfit
    (mul_nonneg hB₃.le (sq_nonneg (A T))) hκ hi₀ hi
    (fun t ht z =>
      ((hcdata.1 (T * t) ⟨mul_nonneg hTpos.le ht.1,
        mul_le_of_le_one_right hTpos.le ht.2⟩).2 z).2)
    (fun z hz => by simpa only [κ, mul_one] using hcdata.2.2 hT₃' z hz)
  let b := pointVarianceNormalization η (d / σ) l
  obtain ⟨_, hbLow, hbHigh⟩ := normBounds (d / σ) l (div_pos hw.d_pos hσ)
    hdσ hlOne hlt
  change b₀ ≤ b at hbLow
  change b ≤ b₁ at hbHigh
  have hb : 0 < b := hb₀.trans_le hbLow
  have hb₁ : 0 < b₁ := hb.trans_le hbHigh
  let IV := ∫ t, κ t 0 ∂observationTimeLaw
  let IQ := ∫ t, (∫ z in cell le', κ t z) ∂observationTimeLaw
  have hVnorm : IV / A T ^ 2 ∈ Icc (Real.exp (-1) * c₃) B₃ :=
    ratio_bounds (pow_pos (hA T) _) (by simpa only [mul_assoc] using hcint.1.1) hcint.1.2
  have hQnorm : IQ / (T * A T ^ 3) ∈
      Icc (Real.exp (-1) * (Real.pi * c₃ ^ 3)) (B₃ * LargeRadiiProof.decayMass) := by
    have hrT := hrsq T hTpos.le
    refine ratio_bounds (mul_pos hTpos (pow_pos (hA T) _)) ?_ ?_
    · calc
        _ = Real.exp (-1) * (Real.pi * (c₃ * r T) ^ 2 * (c₃ * A T ^ 2)) := by
          rw [mul_pow, hrT]
          ring
        _ ≤ _ := hcint.2.1
    · calc
        _ ≤ B₃ * A T ^ 2 * (r T ^ 2 * LargeRadiiProof.decayMass) := hcint.2.2
        _ = _ := by rw [hrT]; ring
  have hVbounds : pointVariance η (d / σ) v μ Pl ξl / A T ^ 2 ∈ Icc aV bV := by
    rw [eV]
    change b⁻¹ * IV / A T ^ 2 ∈ _
    rw [show b⁻¹ * IV / A T ^ 2 = (IV / A T ^ 2) / b by ring]
    exact ⟨div_le_div₀ ((by positivity : 0 ≤ Real.exp (-1) * c₃).trans hVnorm.1)
        hVnorm.1 hb hbHigh,
      div_le_div₀ hB₃.le hVnorm.2 hb₀ hbLow⟩
  have hQbounds : measuredNoise η (d / σ) v μ Pl ξl / A T ^ 3 ∈ Icc aQ bQ := by
    rw [eQ]
    change (meanObservationTime * T)⁻¹ * IQ / A T ^ 3 ∈ _
    rw [show (meanObservationTime * T)⁻¹ * IQ / A T ^ 3 =
        (IQ / (T * A T ^ 3)) / meanObservationTime by ring]
    exact ⟨div_le_div_of_nonneg_right hQnorm.1 hβ.le, div_le_div_of_nonneg_right hQnorm.2 hβ.le⟩
  have hCbounds :
      aN⁻¹ ≤ C ∧ bN ≤ C ∧ aV⁻¹ ≤ C ∧ bV ≤ C ∧ aQ⁻¹ ≤ C ∧ bQ ≤ C := by
    dsimp only [C]
    exact ⟨le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_left _ _))))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_right _ _)))))⟩
  obtain ⟨hCN, hCN', hCV, hCV', hCQ, hCQ'⟩ := hCbounds
  exact ⟨widen_bounds (by dsimp [aN]; positivity) hCN hCN' hNbounds,
    widen_bounds (by dsimp [aV]; positivity) hCV hCV' hVbounds,
    widen_bounds (by dsimp [aQ]; positivity) hCQ hCQ' hQbounds⟩

end KPZ
