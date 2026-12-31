module

public import KPZ.Proofs.Sec08.MomentKernels.RowEquation
public import KPZ.Proofs.Sec08.MomentKernels.TimeMargin
public import KPZ.Proofs.Sec08.Resolvent.SpatialTime
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Closing the weighted Duhamel inequality

Taking a supremum of the time-weighted row norms in Step 4 of the proof of Lemma 8.4
bounds the product of the coupling and that supremum.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

/-- The factor on the left side of the weighted Duhamel inequality. -/
@[expose] public noncomputable def moments_rowScale (lam t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt t * Real.exp (-lam * t))

/-- The ratio of the two time weights in the first-interaction integral. -/
@[expose] public noncomputable def moments_rowRatio (lam t s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-lam * s) * Real.sqrt (t / (t - s)))

private theorem moments_rowScale_pos (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < moments_rowScale lam t := ENNReal.ofReal_pos.2 (by positivity)

private theorem moments_rowScale_ne_top (lam t : ℝ) : moments_rowScale lam t ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private theorem moments_rowScale_div (lam : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    moments_rowScale lam t * (moments_rowScale lam (t - s))⁻¹ = moments_rowRatio lam t s := by
  have ht := hs.trans hst
  have hts := sub_pos.mpr hst
  rw [moments_rowScale, moments_rowScale, moments_rowRatio, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.sqrt_div ht.le]
  congr 1
  rw [← div_eq_mul_inv, mul_comm (Real.exp (-lam * s))]
  have he : Real.exp (-lam * t) = Real.exp (-lam * s) * Real.exp (-lam * (t - s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  field_simp

public theorem moments_heatAverage_measurable (η : Mollifier) {d : ℝ} (l : ℝ≥0∞) (hd : 0 < d)
    (hl : 0 < l) :
    Measurable (fun p : ℝ × Plane => resolventHeatAverage η d l p.1 p.2) := by
  let k (q : (ℝ × Plane) × Plane) := ENNReal.ofReal (heatKernel (2 * q.1.1) q.2)
  let r (q : (ℝ × Plane) × Plane) :=
    ENNReal.ofReal (periodize l (rescale d η.autocorr) (q.1.2 + q.2))
  have hk : Measurable k := (resolvent_measurable_heatKernel.comp
    ((measurable_fst.fst.const_mul _).prodMk measurable_snd)).ennreal_ofReal
  have hr : Measurable r := ((resolvent_continuous_periodize_autocorr η hd hl).measurable.comp
    (measurable_fst.snd.add measurable_snd)).ennreal_ofReal
  exact (hk.mul hr).lintegral_prod_right'

private theorem moments_weighted_duhamel (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 4 ≤ l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {lam : ℝ} (hlam : 0 ≤ lam) {T : ℝ} (hT₄ : T ≤ 4) (U : ℝ≥0∞)
    (hU : ∀ t, 0 < t → t ≤ T → ∀ x,
      moments_rowScale lam t * moments_relativeRow η d v l α T t x ≤ U)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : Plane) :
    moments_rowScale lam t * moments_relativeRow η d v l α T t x ≤ ENNReal.ofReal (5 * Real.sqrt T) +
      (ENNReal.ofReal v * U) * ∫⁻ s in Ioo 0 t, moments_rowRatio lam t s *
        resolventHeatAverage η d l s (x + s • α) := by
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 4).trans_le hl
  let P (s : ℝ) (z : Plane) := ENNReal.ofReal (heatKernel (2 * s) (z - x - s • α))
  let ρ (z : Plane) := ENNReal.ofReal (periodize l (rescale d η.autocorr) z)
  let K (s : ℝ) (z : Plane) := moments_relativeRow η d v l α T (t - s) z
  let V (z : Plane) := ENNReal.ofReal (periodize l (pairPotential η d v) z)
  have he (z : Plane) : V z = ENNReal.ofReal v * ρ z := by
    change ENNReal.ofReal (periodize l (pairPotential η d v) z) = _
    simp only [periodize, pairPotential, ρ]
    rw [tsum_mul_left, ENNReal.ofReal_mul hv]
  have hp : Measurable (fun q : ℝ × Plane => P q.1 q.2) := by
    exact (resolvent_measurable_heatKernel.comp ((measurable_fst.const_mul _).prodMk
      ((measurable_snd.sub_const _).sub (measurable_fst.smul measurable_const)))).ennreal_ofReal
  have hρ : Measurable ρ :=
    (resolvent_continuous_periodize_autocorr η hd hl₀).measurable.ennreal_ofReal
  have hV : Measurable V :=
    (moments_continuous_periodized_pairPotential η hd hl₀).measurable.ennreal_ofReal
  let R (q : ℝ × Plane) := moments_relativeRow η d v l α T q.1 q.2
  have hRm : Measurable R := moments_relativeRow_measurable η hd hl₀ α T
  have harg : Measurable (fun q : ℝ × Plane => (t - q.1, q.2)) :=
    (measurable_fst.const_sub t).prodMk measurable_snd
  have hK : Measurable (fun q : ℝ × Plane => K q.1 q.2) := by
    change Measurable (R ∘ fun q : ℝ × Plane => (t - q.1, q.2))
    exact hRm.comp harg

  have hM : Measurable (fun q : ℝ × Plane => P q.1 q.2 * V q.2 * K q.1 q.2) :=
    (hp.mul (hV.comp measurable_snd)).mul hK
  have hratio : Measurable (moments_rowRatio lam t) := by
    unfold moments_rowRatio
    fun_prop
  have hA (s : ℝ) :
      (∫⁻ z, P s z * ρ z) = resolventHeatAverage η d l s (x + s • α) := by
    conv_lhs => rw [← lintegral_add_right_eq_self (μ := volume) _ (x + s • α)]
    apply lintegral_congr
    intro z
    have hz : z + (x + s • α) - x - s • α = z := by abel
    change ENNReal.ofReal (heatKernel (2 * s) (z + (x + s • α) - x - s • α)) *
      ENNReal.ofReal (periodize l (rescale d η.autocorr) (z + (x + s • α))) =
      ENNReal.ofReal (heatKernel (2 * s) z) *
        ENNReal.ofReal (periodize l (rescale d η.autocorr) (x + s • α + z))
    rw [hz, add_comm z (x + s • α)]

  have hC : moments_rowScale lam t * ENNReal.ofReal (5 * Real.sqrt T / Real.sqrt t) ≤ ENNReal.ofReal (5 * Real.sqrt T) := by
    rw [moments_rowScale, ← ENNReal.ofReal_mul (by positivity)]
    have he' : Real.sqrt t * Real.exp (-lam * t) * (5 * Real.sqrt T / Real.sqrt t) = 5 * Real.sqrt T * Real.exp (-lam * t) := by
      field_simp
    rw [he']
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hlam ht.le])))
  have hrow (s : ℝ) (hs : s ∈ Ioo 0 t) (z : Plane) :
      K s z ≤ (moments_rowScale lam (t - s))⁻¹ * U := by
    have hts := sub_pos.mpr hs.2
    have hu := hU (t - s) hts (by linarith [hs.1]) z
    have h0 := (moments_rowScale_pos lam hts).ne'
    have htop := moments_rowScale_ne_top lam (t - s)
    have hmul := mul_le_mul' (show (moments_rowScale lam (t - s))⁻¹ ≤ _ from le_rfl) hu
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul] using hmul
  have hmain (s : ℝ) (hs : s ∈ Ioo 0 t) :
      moments_rowScale lam t * ∫⁻ z, P s z * V z * K s z ≤
        (ENNReal.ofReal v * U) * (moments_rowRatio lam t s *
          resolventHeatAverage η d l s (x + s • α)) := by
    have hpS : Measurable (fun z : Plane => (s, z)) := measurable_const.prodMk measurable_id
    have hm₁ : Measurable (fun z => P s z * ρ z) := (hp.comp hpS).mul hρ
    have hm₂ : Measurable (fun z => moments_rowRatio lam t s * (P s z * ρ z)) := hm₁.const_mul _
    have hm₃ : Measurable (fun z => P s z * V z * K s z) := by
      change Measurable ((fun q : ℝ × Plane => P q.1 q.2 * V q.2 * K q.1 q.2) ∘
        fun z : Plane => (s, z))
      exact hM.comp hpS

    rw [← hA s, ← lintegral_const_mul _ hm₁, ← lintegral_const_mul _ hm₂, ← lintegral_const_mul _ hm₃]
    apply lintegral_mono
    intro z
    change moments_rowScale lam t * (P s z * V z * K s z) ≤ _
    rw [he]
    calc
      _ ≤ moments_rowScale lam t * (P s z * (ENNReal.ofReal v * ρ z) *
          ((moments_rowScale lam (t - s))⁻¹ * U)) := by gcongr; exact hrow s hs z
      _ = _ := by
        rw [← moments_rowScale_div lam hs.1 hs.2]
        ac_rfl
  have hdD := moments_relativeRow_duhamel η hd hv hl hdl α ht htT (htT.trans hT₄) x
  have heD : moments_relativeRow η d v l α T t x ≤ ENNReal.ofReal (5 * Real.sqrt T / Real.sqrt t) +
      ∫⁻ s in Ioo 0 t, ∫⁻ z, P s z * V z * K s z := hdD
  refine (mul_le_mul' le_rfl heD).trans ?_
  rw [mul_add, ← lintegral_const_mul _ hM.lintegral_prod_right']
  apply add_le_add hC
  have hmA : Measurable (fun s => resolventHeatAverage η d l s (x + s • α)) :=
    (moments_heatAverage_measurable η l hd hl₀).comp
      (measurable_id.prodMk (measurable_const.add (measurable_id.smul measurable_const)))
  have hmAr : Measurable (fun s => moments_rowRatio lam t s * resolventHeatAverage η d l s
      (x + s • α)) := hratio.mul hmA
  rw [← lintegral_const_mul _ hmAr]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hmain)

private theorem moments_scaled_row_finite_bound (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 4 ≤ l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {lam : ℝ} (hlam : 0 ≤ lam) {T t : ℝ} (ht : 0 < t) (htT : t ≤ T) (ht₄ : t ≤ 4) (x : Plane) :
    moments_rowScale lam t * moments_relativeRow η d v l α T t x ≤
      ENNReal.ofReal (5 * Real.sqrt T * Real.exp (v * rescale d η.autocorr 0 * 4)) := by
  refine (mul_le_mul' le_rfl (moments_relativeRow_gaussian_bound η hd hv hl hdl α ht htT ht₄ x)).trans ?_
  rw [moments_rowScale, ← ENNReal.ofReal_mul (by positivity)]
  have he : Real.sqrt t * Real.exp (-lam * t) *
      (Real.exp (v * rescale d η.autocorr 0 * t) * (5 * Real.sqrt T / Real.sqrt t)) =
      5 * Real.sqrt T * Real.exp (-lam * t + v * rescale d η.autocorr 0 * t) := by
    rw [Real.exp_add]
    field_simp
  rw [he]
  have hD := resolvent_rescale_autocorr_nonneg η (d := d) 0
  gcongr
  linarith only [mul_nonneg hlam ht.le, mul_le_mul_of_nonneg_left ht₄ (mul_nonneg hv hD)]

private theorem moments_scaled_row_contraction {u : ℝ≥0∞} (hu : u ≠ ⊤)
    {v c G : ℝ} (hG : 0 ≤ G) (hv : 0 < v) (hc : 0 < c) (hcv : c * v ≤ 1) (he :
      u ≤ ENNReal.ofReal G + ENNReal.ofReal v * u * ENNReal.ofReal (1 / v - c)) :
    ENNReal.ofReal v * u ≤ ENNReal.ofReal (G / c) := by
  have hcoef : 0 ≤ 1 / v - c := sub_nonneg.mpr ((le_div_iff₀ hv).mpr hcv)
  have hR : ENNReal.ofReal G + ENNReal.ofReal v * u * ENNReal.ofReal (1 / v - c) ≠ ⊤ := by finiteness
  have hh := ENNReal.toReal_mono hR he
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hv.le, ENNReal.toReal_ofReal hcoef, ENNReal.toReal_ofReal hG] at hh
  have hh' : v * u.toReal * (1 / v - c) = u.toReal - c * (v * u.toReal) := by
    field_simp
  rw [hh'] at hh
  have hm : v * u.toReal ≤ G / c := (le_div_iff₀ hc).mpr (by linarith)
  rw [← ENNReal.ofReal_toReal hu, ← ENNReal.ofReal_mul hv.le]
  exact ENNReal.ofReal_le_ofReal hm

public theorem moments_row_after_margin (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 < v) (hl : 4 ≤ l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 < c) (hcv : c * v ≤ 1)
    (hmarg : ∀ t : ℝ, 0 < t → t ≤ 4 →
        (∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-lam * s) *
          moments_rowEnvelope η d l s * Real.sqrt (t / (t - s)))) ≤ ENNReal.ofReal (1 / v - c))
    {T : ℝ} (ht : 0 < T) (ht₄ : T ≤ 4) (x : Plane) :
    moments_rowScale lam T * moments_relativeRow η d v l α T T x ≤ ENNReal.ofReal (5 * Real.sqrt T) +
      ENNReal.ofReal (5 * Real.sqrt T / c) * ∫⁻ s in Ioo 0 T, moments_rowRatio lam T s *
        resolventHeatAverage η d l s (x + s • α) := by
  let U := ⨆ r : {r : ℝ // 0 < r ∧ r ≤ T}, ⨆ y : Plane,
    moments_rowScale lam r.1 * moments_relativeRow η d v l α T r.1 y
  have hU (r : ℝ) (hr : 0 < r) (hr₄ : r ≤ T) (y : Plane) :
      moments_rowScale lam r * moments_relativeRow η d v l α T r y ≤ U :=
    (le_iSup (fun y : Plane => moments_rowScale lam r * moments_relativeRow η d v l α T r y) y).trans
      (le_iSup (fun r : {r : ℝ // 0 < r ∧ r ≤ T} => ⨆ y : Plane,
        moments_rowScale lam r.1 * moments_relativeRow η d v l α T r.1 y) ⟨r, hr, hr₄⟩)
  have hUf : U ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le (fun r => iSup_le (fun y =>
      moments_scaled_row_finite_bound η hd hv.le hl hdl α hlam r.2.1 r.2.2 (r.2.2.trans ht₄) y)))
  have hb (r : ℝ) (hr : 0 < r) (hr₄ : r ≤ 4) (y : Plane) :
      (∫⁻ s in Ioo 0 r, moments_rowRatio lam r s *
        resolventHeatAverage η d l s (y + s • α)) ≤ ENNReal.ofReal (1 / v - c) := by
    refine le_trans ?_ (hmarg r hr hr₄)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have H := moments_convolution_min hl η hd hs.1 hdl (y + s • α)
    refine (mul_le_mul' le_rfl H).trans_eq ?_
    change moments_rowRatio lam r s * ENNReal.ofReal (moments_rowEnvelope η d l s) = _
    rw [moments_rowRatio, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  let hW := fun (r : ℝ) (hr : 0 < r) (hr₄ : r ≤ T) (y : Plane) =>
    moments_weighted_duhamel η hd hv.le hl hdl α hlam ht₄ U hU hr hr₄ y
  have hsup : U ≤ ENNReal.ofReal (5 * Real.sqrt T) + ENNReal.ofReal v * U * ENNReal.ofReal (1 / v - c) :=
    iSup_le (fun r => iSup_le (fun y => (hW r.1 r.2.1 r.2.2 y).trans
      (add_le_add_right (mul_le_mul' le_rfl (hb r.1 r.2.1 (r.2.2.trans ht₄) y)) _)))
  exact (hW T ht le_rfl x).trans (add_le_add_right
    (mul_le_mul' (moments_scaled_row_contraction hUf (by positivity) hv hc hcv hsup) le_rfl) _)

end KPZ
