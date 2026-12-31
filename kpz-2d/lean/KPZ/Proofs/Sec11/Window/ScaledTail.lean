module

import KPZ.Proofs.Sec11.GoodScales.Coordinates
public import KPZ.Proofs.Sec11.Window.WeightedTail
import KPZ.Proofs.Sec11.Window.Laws

/-! # Reuniting the gain tail at arbitrary fixed times -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.WindowProof

/-- The extended weighted gain is measurable in the fixed slice. -/
public theorem measurable_slice_weightedGain (α d : ℝ) :
    Measurable (fun f : KernelSlice =>
      weightedGain α (fun x y => f (x,y) + ‖x - y‖ ^ 2 / (2 * d))) := by
  apply measurable_of_Ioi
  intro b
  have he : (fun f : KernelSlice =>
      weightedGain α (fun x y => f (x,y) + ‖x - y‖ ^ 2 / (2 * d))) ⁻¹' Ioi b =
      ⋃ (x : Plane) (y : Plane), {f | b < ENNReal.ofReal
        (|f (x,y) + ‖x - y‖ ^ 2 / (2 * d)| / (1 + ‖x‖ + ‖y‖) ^ α)} := by
    ext f
    simp only [mem_preimage, mem_Ioi, weightedGain, lt_iSup_iff, mem_iUnion, mem_ofPred_eq]
  rw [he]
  apply IsOpen.measurableSet
  apply isOpen_iUnion
  intro x
  apply isOpen_iUnion
  intro y
  have hc : Continuous (fun f : KernelSlice => f (x,y)) := continuous_eval_const _
  exact isOpen_lt continuous_const
    (ENNReal.continuous_ofReal.comp ((hc.add continuous_const).abs.div_const _))

private theorem measurable_landscape_weightedGain (α s t : ℝ) (hst : s < t) :
    Measurable (fun L : Landscape => weightedGain α (landscapeGain L s t hst)) := by
  apply measurable_of_Ioi
  intro b
  have he : (fun L : Landscape => weightedGain α (landscapeGain L s t hst)) ⁻¹' Ioi b =
      ⋃ (x : Plane) (y : Plane), {L | b < ENNReal.ofReal
        (|landscapeGain L s t hst x y| / (1 + ‖x‖ + ‖y‖) ^ α)} := by
    ext L
    simp only [mem_preimage, mem_Ioi, weightedGain, lt_iSup_iff, mem_iUnion, mem_ofPred_eq]
  rw [he]
  apply IsOpen.measurableSet
  apply isOpen_iUnion
  intro x
  apply isOpen_iUnion
  intro y
  let p : OrderedTimes × (Plane × Plane) := (⟨(s,t), hst⟩, (x,y))
  have hc : Continuous (fun L : Landscape => L p) := continuous_eval_const p
  have hg : Continuous (fun L : Landscape => landscapeGain L s t hst x y) :=
    hc.add continuous_const
  exact isOpen_lt continuous_const
    (ENNReal.continuous_ofReal.comp (hg.abs.div_const _))

private theorem reunit_weight {r q α : ℝ} (hα : 0 ≤ α) (x y : Plane) :
    (1 + ‖(Real.sqrt (r * q))⁻¹ • x‖ + ‖(Real.sqrt (r * q))⁻¹ • y‖) ^ α ≤
      (max 1 (Real.sqrt (r * q))⁻¹) ^ α * (1 + ‖x‖ + ‖y‖) ^ α := by
  set k := max 1 (Real.sqrt (r * q))⁻¹
  have hk : 1 ≤ k := le_max_left ..
  have hk0 : 0 ≤ k := by linarith
  have hi : 0 ≤ (Real.sqrt (r * q))⁻¹ := by positivity
  have hnorm (p : Plane) : ‖(Real.sqrt (r * q))⁻¹ • p‖ ≤ k * ‖p‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
  have he : 1 + ‖(Real.sqrt (r * q))⁻¹ • x‖ + ‖(Real.sqrt (r * q))⁻¹ • y‖ ≤
      k * (1 + ‖x‖ + ‖y‖) := by
    rw [mul_add, mul_add, mul_one]
    linarith [hnorm x, hnorm y]
  rw [← Real.mul_rpow hk0 (by positivity)]
  exact Real.rpow_le_rpow (by positivity) he hα

private theorem scale_prefactor {K δ cStar α r q : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hcs : 0 ≤ cStar) (hα : 0 < α)
    (hα' : α ≤ δ / (2 + 2 * cStar))
    (hr : 0 < r) (hr8 : r ≤ 8) (hq : 0 < q)
    (hqlo : K⁻¹ * r ^ cStar ≤ q) (hqhi : q ≤ K * r ^ δ) :
    q * (max 1 (Real.sqrt (r * q))⁻¹) ^ α ≤
      (K * (Real.sqrt K) ^ α * (8 : ℝ) ^ (δ / 4)) * r ^ (3 * δ / 4) := by
  have hK0 : 0 < K := by linarith
  have hℓ : 0 < Real.sqrt (r * q) := by positivity
  have hsqrtK : 1 ≤ Real.sqrt K := (Real.le_sqrt (by norm_num) hK0.le).2 (by simpa using hK)
  have hfac : 1 ≤ (8 : ℝ) ^ (δ / 4) := Real.one_le_rpow (by norm_num) (by positivity)
  have hpowα : α * ((1 + cStar) / 2) ≤ δ / 4 := by
    have := (le_div_iff₀ (show 0 < 2 + 2 * cStar by linarith)).mp hα'
    linarith
  have hℓinv : (Real.sqrt (r * q))⁻¹ ≤ Real.sqrt K * r ^ (-((1 + cStar) / 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hqlo hr.le
    have hbase : K⁻¹ * r ^ (1 + cStar) ≤ r * q := by
      rw [Real.rpow_add hr, Real.rpow_one]
      linarith only [hmul]
    have hs := Real.sqrt_le_sqrt hbase
    rw [Real.sqrt_mul (inv_nonneg.mpr hK0.le), Real.sqrt_inv,
      show Real.sqrt (r ^ (1 + cStar)) = r ^ ((1 + cStar) * (1 / 2 : ℝ)) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]] at hs
    have hs0 : 0 < (Real.sqrt K)⁻¹ * r ^ ((1 + cStar) * (1 / 2 : ℝ)) := by positivity
    have hh := (inv_le_inv₀ hℓ hs0).2 hs
    rw [mul_inv_rev, inv_inv, ← Real.rpow_neg hr.le,
      mul_comm (r ^ (-((1 + cStar) * (1 / 2 : ℝ)))) (Real.sqrt K)] at hh
    simpa only [mul_one_div] using hh
  by_cases hr1 : r ≤ 1
  · have hpow : 1 ≤ r ^ (-((1 + cStar) / 2)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1
      (by linarith)
    have hmax : max 1 (Real.sqrt (r * q))⁻¹ ≤ Real.sqrt K * r ^ (-((1 + cStar) / 2)) :=
      max_le (one_le_mul_of_one_le_of_one_le hsqrtK hpow) hℓinv
    calc
      _ ≤ (K * r ^ δ) * (Real.sqrt K * r ^ (-((1 + cStar) / 2))) ^ α := by gcongr
      _ = K * (Real.sqrt K) ^ α * r ^ (δ - α * ((1 + cStar) / 2)) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg hr.le _),
          ← Real.rpow_mul hr.le, show -((1 + cStar) / 2) * α = -(α * ((1 + cStar) / 2)) by ring,
          Real.rpow_sub hr, Real.rpow_neg hr.le]
        ring
      _ ≤ _ := by
        have hle := Real.rpow_le_rpow_of_exponent_ge hr hr1
          (show 3 * δ / 4 ≤ δ - α * ((1 + cStar) / 2) by linarith)
        calc
          _ ≤ K * (Real.sqrt K) ^ α * r ^ (3 * δ / 4) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
          _ ≤ _ := by
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hfac) (by positivity)
  · have hr' : 1 ≤ r := le_of_not_ge hr1
    have hpow : r ^ (-((1 + cStar) / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr'
      (by linarith)
    have hmax : max 1 (Real.sqrt (r * q))⁻¹ ≤ Real.sqrt K :=
      max_le hsqrtK (hℓinv.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hpow))
    calc
      _ ≤ (K * r ^ δ) * (Real.sqrt K) ^ α := by gcongr
      _ = K * (Real.sqrt K) ^ α * r ^ (δ / 4) * r ^ (3 * δ / 4) := by
        rw [mul_assoc (K * (Real.sqrt K) ^ α), ← Real.rpow_add hr,
          show δ / 4 + 3 * δ / 4 = δ by ring]
        ring
      _ ≤ _ := by gcongr

private theorem q_bounds {C δ cStar r q : ℝ} (hC : 1 ≤ C)
    (hδ : 0 ≤ δ) (hcs : 0 ≤ cStar) (hr : 0 < r) (hr8 : r ≤ 8) (hq : 0 < q)
    (hsmall : r ≤ 1 → C⁻¹ * (1 / r) ^ δ ≤ 1 / q ∧ 1 / q ≤ C * (1 / r) ^ cStar)
    (hlarge : 1 ≤ r → C⁻¹ * r ^ δ ≤ q ∧ q ≤ C * r ^ cStar) :
    (C * (8 : ℝ) ^ cStar)⁻¹ * r ^ cStar ≤ q ∧ q ≤ C * (8 : ℝ) ^ cStar * r ^ δ := by
  have hC0 : 0 < C := by linarith
  have h8 : 1 ≤ (8 : ℝ) ^ cStar := Real.one_le_rpow (by norm_num) hcs
  have hC8 : C ≤ C * (8 : ℝ) ^ cStar := le_mul_of_one_le_right hC0.le h8
  by_cases h : r ≤ 1
  · obtain ⟨hl, hh⟩ := hsmall h
    simp only [one_div, Real.inv_rpow hr.le] at hl hh
    have h1 := (inv_le_inv₀ (show 0 < C * (r ^ cStar)⁻¹ by positivity)
      (inv_pos.mpr hq)).2 hh
    have h2 := (inv_le_inv₀ (inv_pos.mpr hq)
      (show 0 < C⁻¹ * (r ^ δ)⁻¹ by positivity)).2 hl
    rw [mul_inv_rev, inv_inv, mul_comm, inv_inv] at h1
    simp only [mul_inv_rev, inv_inv] at h2
    rw [mul_comm] at h2
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hC0 hC8) (by positivity)).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right hC8 (by positivity))⟩
  · have hr1 := le_of_not_ge h
    obtain ⟨hl, hh⟩ := hlarge hr1
    have hR := Real.rpow_le_rpow hr.le hr8 hcs
    have hpow := Real.one_le_rpow hr1 hδ
    constructor
    · calc
        _ ≤ (C * (8 : ℝ) ^ cStar)⁻¹ * (8 : ℝ) ^ cStar := by gcongr
        _ = C⁻¹ := by field_simp
        _ ≤ _ := (le_mul_of_one_le_right (by positivity) hpow).trans hl
    · exact (hh.trans (mul_le_mul_of_nonneg_left hR hC0.le)).trans
        (le_mul_of_one_le_right (by positivity) hpow)

/-- The weighted gain on any fixed interval of length at most eight, in the units
of the original limit. The reserve of exponent is the one in Step 1 of the proof of Lemma 11.5. -/
public theorem fixed_gain_tail
    (h1 : strong_limit_rescale_and_moments.Stmt)
    (h2 : strong_limit_exists_and_fixed_time_properties.Stmt)
    (h3 : scaled_kernel_estimates.Stmt)
    (η : Mollifier) (Cw δ cStar G α : ℝ) (hw : 1 ≤ Cw)
    (hg : HasUniformGrowthBounds η Cw δ cStar G)
    (hα : 0 < α) (hα' : α ≤ δ / (2 + 2 * cStar)) :
    ∃ B C c : ℝ, 0 < B ∧ 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
        ∀ s t : ℝ, ∀ hst : s < t, t - s ≤ 8 →
          ∀ z ≥ (1 : ℝ),
            P {ω | ENNReal.ofReal (B * (t - s) ^ (3 * δ / 4) * z) <
              weightedGain α (landscapeGain (Z ω).1 s t hst)} ≤
            ENNReal.ofReal (C * Real.exp (-c * z)) := by
  obtain ⟨C, c, hC, hc, htail⟩ := strong_limit_weighted_gain_tail_holds_of h1 h2 h3 η Cw δ cStar G α hw hg hα
  obtain ⟨K₀, _, _, hK₀, _, hmom⟩ := h1 η Cw δ cStar G hw hg
  have hδ := hg.1
  have hcs : 0 ≤ cStar := hδ.le.trans hg.2.1
  let K := K₀ * (8 : ℝ) ^ cStar
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hK₀ (Real.one_le_rpow (by norm_num) hcs)
  let B := K * (Real.sqrt K) ^ α * (8 : ℝ) ^ (δ / 4)
  have hK0 : 0 < K := by linarith
  refine ⟨B, C, c, by dsimp [B]; positivity, hC, hc, ?_⟩
  intro Ω _ P _ Z hZ s t hst ht8 z hz
  let r := t - s
  have hr : 0 < r := sub_pos.mpr hst
  let Q := limitSize P (fun ω => (Z ω).1)
  let q := Q r hr
  obtain ⟨hun, hQ, hrange, _⟩ := hmom Ω P Z hZ
  obtain ⟨_, hq, _, hscaled⟩ := hun r hr
  obtain ⟨hql, hqu⟩ := q_bounds hK₀ hδ.le hcs hr ht8 hq
    (fun h => by simpa only [hQ] using hrange 1 r hr h)
    (fun h => by simpa only [hQ, div_one] using hrange r 1 zero_lt_one h)
  have hfac := scale_prefactor hK hδ hcs hα hα' hr ht8 hq hql hqu
  let W := fun ω => rescaleLimit r q hr (Z ω)
  let a := s / r
  let A := {L : Landscape | ENNReal.ofReal z < weightedGain α (landscapeGain L 0 1 zero_lt_one)}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_landscape_weightedGain α 0 1 zero_lt_one)
  have hWm := hscaled.choose_spec.2.1
  have hshift := ((h2 η Cw hw).2 Ω P W hscaled).2.2.2.2.2.1 a 0
  have hshift' := measure_translate_eq hWm hshift hA
  refine (measure_mono (show {ω | ENNReal.ofReal (B * (t - s) ^ (3 * δ / 4) * z) <
      weightedGain α (landscapeGain (Z ω).1 s t hst)} ⊆
      {ω | (translateLimit a 0 (W ω)).1 ∈ A} from ?_)).trans
    (hshift'.le.trans (htail Ω P W hscaled z hz))
  intro ω hω
  by_contra hn
  have hwgain : weightedGain α (landscapeGain (translateLimit a 0 (W ω)).1 0 1 zero_lt_one) ≤
      ENNReal.ofReal z := le_of_not_gt hn
  change ENNReal.ofReal (B * r ^ (3 * δ / 4) * z) <
    weightedGain α (landscapeGain (Z ω).1 s t hst) at hω
  unfold weightedGain at hω hwgain
  obtain ⟨x, hx⟩ := lt_iSup_iff.mp hω
  obtain ⟨y, hy⟩ := lt_iSup_iff.mp hx
  let ℓ := Real.sqrt (r * q)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hs : r * (0 + a) = s := by dsimp [a]; field_simp; ring
  have ht : r * (1 + a) = t := by dsimp [a]; field_simp; dsimp [r]; ring
  have hsa : 0 + a < 1 + a := by linarith
  have hscaledval :
      landscapeGain (translateLimit a 0 (W ω)).1 0 1 zero_lt_one (ℓ⁻¹ • x) (ℓ⁻¹ • y) =
        q⁻¹ * landscapeGain (Z ω).1 s t hst x y := by
    rw [gain_translate, add_zero, add_zero, GoodScalesProof.gain_rescale r q hr hq _ _ _ hsa]
    change q⁻¹ * landscapeGain (Z ω).1 (r * (0 + a)) (r * (1 + a)) _ (ℓ • ℓ⁻¹ • x) (ℓ • ℓ⁻¹ • y) = _
    simp only [smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul, hs, ht]
  have hval := (le_iSup_of_le (ℓ⁻¹ • x) (le_iSup _ (ℓ⁻¹ • y))).trans hwgain
  rw [hscaledval, abs_mul, abs_of_nonneg (inv_nonneg.mpr hq.le)] at hval
  have hwt : 0 < (1 + ‖ℓ⁻¹ • x‖ + ‖ℓ⁻¹ • y‖) ^ α := by positivity
  have hreal := (div_le_iff₀ hwt).mp ((ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ z)).mp hval)
  have hbx : |landscapeGain (Z ω).1 s t hst x y| ≤
      q * (1 + ‖ℓ⁻¹ • x‖ + ‖ℓ⁻¹ • y‖) ^ α * z := by
    have he := mul_le_mul_of_nonneg_left hreal hq.le
    rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at he
    linarith only [he]
  have haux := reunit_weight (r := r) (q := q) hα.le x y
  have hb : 0 < (1 + ‖x‖ + ‖y‖) ^ α := by positivity
  apply (not_lt_of_ge _ hy)
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hb).2
  calc
    _ ≤ q * ((max 1 ℓ⁻¹) ^ α * (1 + ‖x‖ + ‖y‖) ^ α) * z := by
      exact hbx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haux hq.le)
        (by linarith))
    _ = (q * (max 1 ℓ⁻¹) ^ α) * z * (1 + ‖x‖ + ‖y‖) ^ α := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by linarith)) hb.le

end KPZ.WindowProof
