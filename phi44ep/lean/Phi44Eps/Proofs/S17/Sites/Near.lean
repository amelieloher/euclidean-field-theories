module

public import Phi44Eps.Statements.S17.FastPart
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S16.Size.Mean
import Phi44Eps.Proofs.S16.Laws.Tower
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Windows.Size
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Near sites

Equation (e.junc.near), paper lines 7278–7283. The logarithmic change of centre
bounds the spatial weight. On the exceptional set the fourth moment of the
size and the Gaussian tail control its restricted second moment.
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

private theorem csSites {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ k, f k * g k ∂μ ≤ (∫⁻ k, f k ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ k, g k ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  simpa only [Pi.mul_apply, ENNReal.rpow_ofNat] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable hg.aemeasurable

private theorem squareHalfSites (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

public theorem conditionalSquareSites {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ k, f k ∂μ) ^ 2 ≤ ∫⁻ k, f k ^ 2 ∂μ := by
  have h := csSites μ hf (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [mul_one, one_pow, lintegral_const, measure_univ, ENNReal.one_rpow] at h
  exact (pow_le_pow_left' h 2).trans_eq (squareHalfSites _)

public theorem obsIntegralTowerSites {M : ObsModel} (ha : M.IsAdmissible)
    {R s t : ℝ} (h : M.Fld) (ht : 0 < t) (hts : t ≤ s) (hsR : s ≤ R)
    {G : M.Fld → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ k, ∫⁻ q, G q ∂M.obsLaw t (.ofReal s) k ∂M.obsLaw s (.ofReal R) h) =
      ∫⁻ q, G q ∂M.obsLaw t (.ofReal R) h := by
  have hR : 0 < R := ht.trans_le (hts.trans hsR)
  have hb : IsChainBase (.ofReal R) h := ⟨ENNReal.ofReal_pos.2 hR, fun htop => absurd htop ENNReal.ofReal_ne_top⟩
  obtain ⟨hm, he⟩ := (observationTower M ha _ h hb t ht (ENNReal.ofReal_le_ofReal (hts.trans hsR))).2.2.2.1 s hts (ENNReal.ofReal_le_ofReal hsR)
  have eq (k : M.Fld) : (∫⁻ q, G q ∂M.obsLaw t (.ofReal s) k) = ∫⁻ p, G p.2 ∂M.pairLaw t (.ofReal s) k :=
    lintegral_map hG measurable_snd
  simp_rw [eq]
  change _ = ∫⁻ q, G q ∂(M.pairLaw t (.ofReal R) h).map Prod.snd
  rw [lintegral_map hG measurable_snd, he, Measure.lintegral_bind (f := fun p : M.Fld × M.Fld => G p.2) hm.aemeasurable (hG.comp measurable_snd).aemeasurable]

public theorem measurableObsIntegralSites {M : ObsModel} (ha : M.IsAdmissible)
    {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) {G : M.Fld → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun k => ∫⁻ q, G q ∂M.obsLaw t (.ofReal s) k) := by
  have eq (k : M.Fld) : (∫⁻ q, G q ∂M.obsLaw t (.ofReal s) k) = ∫⁻ p, G p.2 ∂M.pairLaw t (.ofReal s) k :=
    lintegral_map hG measurable_snd
  simp_rw [eq]
  exact (Measure.measurable_lintegral (hG.comp measurable_snd)).comp
    (ObsLaws.measurable_pairLaw ha.param.1 t (ht.trans_le hts))

public theorem sizeMeasurableSites (M : ObsModel) (s : ℝ) (x : TorusSite M.N) :
    Measurable (M.size s x) := by
  unfold ObsModel.size obsSize
  apply Measurable.const_add
  apply Measurable.iSup
  intro z
  have h : Measurable fun k : M.Fld => |k z| := continuous_abs.measurable.comp (measurable_pi_apply z)
  exact (h.const_mul _).div_const _

private theorem nearWeightSites {M : ObsModel} {C₁ Λ R s : ℝ} (hC : 0 < C₁)
    (hs : 0 < s) (hsR : s ≤ R) (hΛ : 1 ≤ Λ) (hl : 1 ≤ cutRadius C₁ Λ R s)
    (k : M.Fld) (x x₀ : TorusSite M.N) (hx : torusNorm (x - x₀) ≤ cutRadius C₁ Λ R s * R) :
    (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x k ≤
      (256 * (C₁⁻¹ + Real.exp 1 + 1)) * cutRadius C₁ Λ R s ^ 9 * M.size s x₀ k := by
  let l := cutRadius C₁ Λ R s
  let d := torusNorm (x - x₀)
  have hd : 0 ≤ d := norm_nonneg _
  have hR := hs.trans_le hsR
  have hdl : d / R ≤ l := (div_le_iff₀ hR).2 hx
  have h_ratio : 1 ≤ R / s := (one_le_div hs).2 hsR
  have hlog : Real.log (R / s) ≤ l / C₁ := by
    change _ ≤ (C₁ * (Λ + Real.log (R / s))) / C₁
    rw [mul_div_cancel_left₀ _ hC.ne']
    linarith
  have hlog' : Real.log (Real.exp 1 + d / s) ≤ (C₁⁻¹ + Real.exp 1 + 1) * l := by
    have h1 : Real.exp 1 + d / s ≤ R / s * (Real.exp 1 + d / R) := by
      rw [mul_add, show R / s * (d / R) = d / s by field_simp]
      exact add_le_add_left (le_mul_of_one_le_left (Real.exp_pos _).le h_ratio) _
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (div_pos hR hs).ne' (by positivity)] at h2
    have h3 := Real.log_le_sub_one_of_pos (show 0 < Real.exp 1 + d / R by positivity)
    have hlog2 : Real.log (R / s) ≤ l * C₁⁻¹ := by simpa only [div_eq_mul_inv] using hlog
    have he := mul_le_mul_of_nonneg_left hl (Real.exp_pos 1).le
    linarith only [h2, h3, hlog2, hdl, he]
  have hB : 1 ≤ (C₁⁻¹ + Real.exp 1 + 1) * l := by
    apply one_le_mul_of_one_le_of_one_le _ hl
    have := Real.exp_pos 1
    have := inv_pos.mpr hC
    linarith
  have hsqrt : √(Real.log (Real.exp 1 + d / s)) ≤ (C₁⁻¹ + Real.exp 1 + 1) * l := by
    exact Real.sqrt_le_iff.2 ⟨by linarith, hlog'.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ (C₁⁻¹ + Real.exp 1 + 1) * l by linarith)])⟩
  have hsize := (obsSizeShift M.N M.ε s k x x₀ hs).1
  have hsize0 : 0 ≤ M.size s x₀ k := zero_le_one.trans (one_le_obsSize hs.le x₀ k)
  have hp : (1 + d / R) ^ 8 ≤ (2 * l) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
  calc
    _ ≤ (2 * l) ^ 8 * (((C₁⁻¹ + Real.exp 1 + 1) * l) * M.size s x₀ k) :=
      mul_le_mul hp (hsize.trans (mul_le_mul_of_nonneg_right hsqrt hsize0))
        (zero_le_one.trans (one_le_obsSize hs.le x k)) (by positivity)
    _ = _ := by ring

private theorem truncatedSizeSites {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {v : Ω → ℝ} (hv : Measurable v) (hv0 : ∀ k, 0 ≤ v k) {Λ : ℝ}
    (hfour : ∫⁻ k, ENNReal.ofReal (v k ^ 4) ∂μ ≤ ENNReal.ofReal (Real.exp (4 * Λ)))
    (htail : μ {k | Λ ^ 2 < v k} ≤ ENNReal.ofReal (Real.exp (-8 * Λ)))
    {Q : Ω → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ k, ENNReal.ofReal (v k) * Q k ∂μ ≤
      ENNReal.ofReal (Λ ^ 2) * (∫⁻ k, Q k ∂μ) + ENNReal.ofReal (Real.exp (-Λ)) * (∫⁻ k, Q k ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  let E := {k | Λ ^ 2 < v k}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hv
  let V : Ω → ℝ≥0∞ := fun k => ENNReal.ofReal (v k)
  have hV : Measurable V := hv.ennreal_ofReal
  have hsq : ∫⁻ k in E, V k ^ 2 ∂μ ≤ ENNReal.ofReal (Real.exp (-2 * Λ)) := by
    have hc := csSites (μ.restrict E) (hV.pow_const 2) (measurable_const (a := (1 : ℝ≥0∞)))
    simp only [mul_one, one_pow, lintegral_const, Measure.restrict_apply_univ, ← pow_mul, one_mul] at hc
    have h4 : ∫⁻ k in E, V k ^ 4 ∂μ ≤ ENNReal.ofReal (Real.exp (4 * Λ)) := by
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
      simpa only [V, ENNReal.ofReal_pow (hv0 _)] using hfour
    refine hc.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h4 (show 0 ≤ (1 / 2 : ℝ) by norm_num)) (ENNReal.rpow_le_rpow htail (show 0 ≤ (1 / 2 : ℝ) by norm_num))).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _), ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 2
    ring
  have hsplit : ∀ k, V k * Q k ≤ ENNReal.ofReal (Λ ^ 2) * Q k + E.indicator (fun k => V k * Q k) k := by
    intro k
    by_cases hk : k ∈ E
    · rw [Set.indicator_of_mem hk]; exact le_add_left le_rfl
    · rw [Set.indicator_of_notMem hk, add_zero]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_not_gt hk)) le_rfl
  calc
    _ ≤ ∫⁻ k, ENNReal.ofReal (Λ ^ 2) * Q k + E.indicator (fun k => V k * Q k) k ∂μ := lintegral_mono hsplit
    _ = ENNReal.ofReal (Λ ^ 2) * (∫⁻ k, Q k ∂μ) + ∫⁻ k in E, V k * Q k ∂μ := by
      have hm : Measurable (fun k => ENNReal.ofReal (Λ ^ 2) * Q k) := measurable_const.mul hQ
      rw [lintegral_add_left hm, lintegral_const_mul _ hQ, lintegral_indicator hE]
    _ ≤ _ := by
      apply add_le_add le_rfl
      refine (csSites (μ.restrict E) hV hQ).trans ?_
      have hQsq : ∫⁻ k in E, Q k ^ 2 ∂μ ≤ ∫⁻ k, Q k ^ 2 ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
      refine (mul_le_mul' (ENNReal.rpow_le_rpow hsq (show 0 ≤ (1 / 2 : ℝ) by norm_num)) (ENNReal.rpow_le_rpow hQsq (show 0 ≤ (1 / 2 : ℝ) by norm_num))).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2
      ring_nf

private theorem largeFourthSites {A : ℝ} (hA : 0 < A) :
    ∀ᶠ Λ : ℝ in atTop, A * (1 + Λ) ^ 4 ≤ Real.exp (4 * Λ) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 4 (show 0 < (4 : ℝ) by norm_num)).bound
    (show 0 < (16 * A)⁻¹ by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with Λ hΛ h1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at hΛ
  have hp := pow_le_pow_left₀ (show 0 ≤ 1 + Λ by linarith) (show 1 + Λ ≤ 2 * Λ by linarith) 4
  rw [mul_pow] at hp
  calc
    _ ≤ A * (2 ^ 4 * Λ ^ 4) := mul_le_mul_of_nonneg_left hp hA.le
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ 16 * A by positivity)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hh
      linarith only [hh]

/-- The contribution of the near sites, (e.junc.near), line 7283. -/
public theorem nearSites : NearSites.Stmt := by
  intro K C₁ C₂ hC₁
  obtain ⟨c, ⟨Cm, hCm, gm, hgm, Hm⟩, ⟨Ct, hCt, gt, hgt, Ht⟩, ⟨Ca, hCa, ga, hga, Ha⟩⟩ :=
    ((obsNaturalSizeMoments K).and ((obsNaturalSizeTail K).and (NaturalSize.size_mean_le K))).exists
  let D := 256 * (C₁⁻¹ + Real.exp 1 + 1)
  let C := D * max 1 C₂
  have hD : 0 < D := by positivity
  have hC : 0 < C := mul_pos hD (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨C, hC, ?_⟩
  obtain ⟨rm, Hm⟩ := eventually_atTop.1 Hm
  obtain ⟨rt, Ht⟩ := eventually_atTop.1 Ht
  obtain ⟨ra, Ha⟩ := eventually_atTop.1 Ha
  let r₀ := max 1 (max rm (max rt ra))
  let g₀ := min gm (min gt ga)
  have hg₀ : 0 < g₀ := lt_min hgm (lt_min hgt hga)
  refine ⟨r₀, ?_⟩
  have hsmall := forJunctionConstants_small hg₀
  unfold ForJunctionConstants at hsmall
  filter_upwards [hsmall] with k hk
  filter_upwards [hk, eventually_ge_atTop (max 1 (max C₁⁻¹ (max (4 * (Ca + 1)) (36 * Ct)))), largeFourthSites (hCm 4)] with Λ hgb hlarge hfour Rstar hRs
  have hΛ : 1 ≤ Λ := (le_max_left _ _).trans hlarge
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hl₀ : C₁⁻¹ ≤ Λ := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge)
  have hΛa : 4 * (Ca + 1) ≤ Λ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlarge))
  have hΛt : 36 * Ct ≤ Λ := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlarge))
  have hR1 : 1 ≤ Rstar := (le_max_left _ _).trans hRs
  obtain ⟨em, hem, Hm⟩ := Hm Rstar ((le_max_left _ _).trans ((le_max_right _ _).trans hRs))
  obtain ⟨et, het, Ht⟩ := Ht Rstar ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRs)))
  obtain ⟨ea, hea, Ha⟩ := Ha Rstar ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRs)))
  let e := min (1 / 5) (min em (min et ea))
  refine ⟨e, lt_min (by norm_num) (lt_min hem (lt_min het hea)), ?_⟩
  intro M Rmax hM R s t h x₀ hs hsR hR ht hts hb F f hF hf hfbound
  have hAd := hM.isAdmissible (le_min_iff.mp (le_refl e)).1 (zero_lt_one.trans_le hR1)
  have hgb' : JunctionConstants.gbar ⟨k, Λ, M.s₀⟩ ≤ g₀ := hgb.exists.choose_spec.1.2
  have hm := Hm M _ Rmax (hgb'.trans (min_le_left _ _)) {hM with ε_le := hM.ε_le.trans ((min_le_right _ _).trans (min_le_left _ _))}
  have ht' := Ht M _ Rmax (hgb'.trans ((min_le_right _ _).trans (min_le_left _ _))) {hM with ε_le := hM.ε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))}
  have ha := Ha M _ Rmax (hgb'.trans ((min_le_right _ _).trans (min_le_right _ _))) {hM with ε_le := hM.ε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))}
  have hs₀ : M.s₀ ≤ s := by linarith [hAd.s₀_pos]
  have hspos : 0 < s := hAd.s₀_pos.trans_le hs₀
  have htpos : 0 < t := hAd.s₀_pos.trans_le ht
  have hRpos : 0 < R := hspos.trans_le hsR
  have hsR' := ENNReal.ofReal_le_ofReal hsR
  have hbase : M.IsSizedBase Rmax (.ofReal R) h :=
    ⟨⟨⟨⟨ENNReal.ofReal_pos.2 hRpos, fun htop => absurd htop ENNReal.ofReal_ne_top⟩,
      (ENNReal.ofReal_lt_ofReal_iff hRpos).2 (by linarith [hAd.s₀_pos])⟩,
      ENNReal.ofReal_le_ofReal (hs.trans hsR)⟩, Or.inl (ENNReal.ofReal_le_ofReal hR)⟩
  have hpow : (s / R) ^ ((3 - M.α) / 2) ≤ 1 := Real.rpow_le_one
    (div_nonneg hspos.le hRpos.le) ((div_le_one hRpos).2 hsR) (by unfold ObsModel.α alphaExp; linarith [hAd.ε_le])
  have hsize0 : 0 ≤ M.size R x₀ h := zero_le_one.trans (one_le_obsSize hRpos.le x₀ h)
  have hprod : (s / R) ^ ((3 - M.α) / 2) * M.size R x₀ h ≤ Λ :=
    (mul_le_mul_of_nonneg_right hpow hsize0).trans (by simpa only [one_mul] using hb)
  let μ := M.obsLaw s (.ofReal R) h
  have instNearProb : IsProbabilityMeasure μ := ObsLaws.isProbabilityMeasure_obsLaw hAd.param.1 _ _ _
  let v := M.size s x₀
  have hv := sizeMeasurableSites M s x₀
  have hv0 (q : M.Fld) : 0 ≤ v q := zero_le_one.trans (one_le_obsSize hspos.le x₀ q)
  obtain ⟨hi4, hm4⟩ := hm (.ofReal R) h hbase s hs₀ hsR' (hsR.trans hR) x₀ 4 (by norm_num)
  rw [ENNReal.toReal_ofReal hRpos.le] at hm4
  norm_num only [Real.rpow_ofNat] at hi4 hm4
  have h4 : ∫⁻ q, ENNReal.ofReal (v q ^ 4) ∂μ ≤ ENNReal.ofReal (Real.exp (4 * Λ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi4 (ae_of_all _ fun q => pow_nonneg (hv0 q) _)]
    exact ENNReal.ofReal_le_ofReal ((hm4.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hprod 1) 4) (hCm 4).le)).trans hfour)
  have hmean := ha R h (by linarith [hAd.s₀_pos]) hR s hs₀ hsR x₀
  have hmean' : M.size s x₀ (fieldMean μ) ≤ Λ ^ 2 / 2 := by
    refine hmean.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hprod hCa.le) 1).trans ?_)
    have hp := mul_le_mul_of_nonneg_right hΛa hΛ0.le
    nlinarith only [hp, hΛ]
  have htail' := ht' (.ofReal R) h hbase s hs₀ hsR' (hsR.trans hR) x₀ (Λ ^ 2 / 2) (by positivity)
  have htail : μ {q | Λ ^ 2 < v q} ≤ ENNReal.ofReal (Real.exp (-8 * Λ)) := by
    have hset : {q | Λ ^ 2 < v q} ⊆ {q | 1 + Λ ^ 2 / 2 < M.size s x₀ (q - fieldMean μ)} := by
      intro q hq
      have h := NaturalSize.obsSize_le_add (ε := M.ε) hspos x₀ q (fieldMean μ)
      change v q ≤ M.size s x₀ (fieldMean μ) + (M.size s x₀ (q - fieldMean μ) - 1) at h
      change Λ ^ 2 < v q at hq
      change 1 + Λ ^ 2 / 2 < _
      linarith
    refine (measure_mono hset).trans ?_
    rw [← ofReal_measureReal (μ := μ)]
    apply ENNReal.ofReal_le_ofReal
    refine htail'.trans ?_
    have hCtΛ : Ct ≤ Λ := by linarith
    have hpow3 : Λ ≤ Λ ^ (3 : ℕ) := le_self_pow₀ hΛ (by norm_num)
    have hquot : 9 * Λ ≤ (Λ ^ 2 / 2) ^ 2 / Ct := by
      rw [le_div_iff₀ hCt]
      have hp := mul_le_mul_of_nonneg_right (hΛt.trans hpow3) hΛ0.le
      nlinarith only [hp]
    calc
      _ ≤ Real.exp Λ * Real.exp (-(9 * Λ)) := mul_le_mul
        (hCtΛ.trans (by linarith [Real.add_one_le_exp Λ])) (Real.exp_le_exp.2 (neg_le_neg hquot)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  let l := cutRadius C₁ Λ R s
  have hl : 1 ≤ l := by
    have hh := mul_le_mul_of_nonneg_left hl₀ hC₁.le
    rw [mul_inv_cancel₀ hC₁.ne'] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hspos).2 hsR))) hC₁.le)
  let Q : M.Fld → ℝ≥0∞ := fun q => ∫⁻ q', ENNReal.ofReal (F q' ^ 2) ∂M.obsLaw t (.ofReal s) q
  have hmQ : Measurable Q := by
    exact measurableObsIntegralSites hAd htpos hts (hF.pow_const 2).ennreal_ofReal
  have hQ1 : ∫⁻ q, Q q ∂μ = ∫⁻ q, ENNReal.ofReal (F q ^ 2) ∂M.obsLaw t (.ofReal R) h :=
    obsIntegralTowerSites hAd h htpos hts hsR (hF.pow_const 2).ennreal_ofReal
  have hQ2 : ∫⁻ q, Q q ^ 2 ∂μ ≤ ∫⁻ q, ENNReal.ofReal (F q ^ 4) ∂M.obsLaw t (.ofReal R) h := by
    refine (lintegral_mono fun q => ?_).trans_eq (obsIntegralTowerSites hAd h htpos hts hsR (hF.pow_const 4).ennreal_ofReal)
    have instNearCondProb : IsProbabilityMeasure (M.obsLaw t (.ofReal s) q) := ObsLaws.isProbabilityMeasure_obsLaw hAd.param.1 t (.ofReal s) q
    have hcs := conditionalSquareSites (M.obsLaw t (.ofReal s) q) (hF.pow_const 2).ennreal_ofReal
    refine hcs.trans_eq (lintegral_congr fun y => ?_)
    rw [← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
  have hpoint (q : M.Fld) :
      (∑ x, (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x q * (if torusNorm (x - x₀) ≤ l * R then f q x else 0) ^ 2) ≤ D * l ^ 9 * v q * sqNorm (f q) := by
    rw [sqNorm, mul_sum]
    refine sum_le_sum fun x _ => ?_
    split_ifs with hx
    · exact mul_le_mul_of_nonneg_right (nearWeightSites hC₁ hspos hsR hΛ hl q x x₀ hx) (sq_nonneg _)
    · simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hD.le (pow_nonneg (zero_le_one.trans hl) _)) (hv0 q)) (sq_nonneg _)
  have hpt (q : M.Fld) : ENNReal.ofReal (D * l ^ 9 * v q * sqNorm (f q)) ≤
      ENNReal.ofReal (C * l ^ 9 * s ^ M.α) * (ENNReal.ofReal (v q) * Q q) := by
    have hp : ENNReal.ofReal (sqNorm (f q)) ≤ ENNReal.ofReal (max 1 C₂ * s ^ M.α) * Q q :=
      (hfbound q).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hspos.le _))) le_rfl)
    have hd : 0 ≤ D * l ^ 9 := mul_nonneg hD.le (pow_nonneg (zero_le_one.trans hl) _)
    rw [ENNReal.ofReal_mul (mul_nonneg hd (hv0 q)), ENNReal.ofReal_mul hd]
    refine (mul_le_mul' le_rfl hp).trans_eq ?_
    calc
      _ = (ENNReal.ofReal (D * l ^ 9) * ENNReal.ofReal (max 1 C₂ * s ^ M.α)) * (ENNReal.ofReal (v q) * Q q) := by ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul hd]
        congr 2
        dsimp [C]
        ring
  unfold ObsModel.weightedSqOn ObsModel.weightedSq
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal (D * l ^ 9 * v q * sqNorm (f q)) ∂μ :=
      lintegral_mono fun q => ENNReal.ofReal_le_ofReal (hpoint q)
    _ ≤ ∫⁻ q, ENNReal.ofReal (C * l ^ 9 * s ^ M.α) * (ENNReal.ofReal (v q) * Q q) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (C * l ^ 9 * s ^ M.α) * (∫⁻ q, ENNReal.ofReal (v q) * Q q ∂μ) :=
      lintegral_const_mul _ (hv.ennreal_ofReal.mul hmQ)
    _ ≤ _ := by
      refine mul_le_mul' le_rfl ((truncatedSizeSites μ hv hv0 h4 htail hmQ).trans ?_)
      rw [hQ1]
      exact add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hQ2 (by norm_num)))

end Phi44Eps.Proofs
