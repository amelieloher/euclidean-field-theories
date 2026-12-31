module

public import KPZ.Proofs.Sec08.MomentKernels.RowMargin
import KPZ.Proofs.Sec08.MomentKernels.Relative
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Common.Lattice
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Lemma 3.2 of the SHF paper: the Duhamel remainder in row norms

The proof of Lemma 3.2 (`l.kernel`, `paper-shf/sections/03-junction.tex`, Section 3.2) bounds the
difference `k_t - k⁰_t` through Duhamel's formula (e.duhamel) and the norm
`Υ = sup √t e^{-μt} ‖k_t(x,·)‖`. This file:
* closes the weighted Duhamel inequality with a margin `c` that is only required for the times
  `t ≤ T` (`junction_row_sup`): `v Υ ≤ 5√T / c`; this is the step "`v Υ ≤ C/(1 + log(1/a))`";
* bounds the row norm of the remainder `k_t - k⁰_t`, summed over the periods
  (`junction_remainder_row`).

The arguments are those of `moments_row_after_margin` (Lemma 8.4 of the original paper, Step 4,
`KPZ/Proofs/Sec08/MomentKernels/RowMargin.lean`), whose private helpers are copied here: there the
margin is required for all `t ≤ 4`, here only up to `T`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF

private theorem rowScale_pos (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < moments_rowScale lam t := ENNReal.ofReal_pos.2 (by positivity)

private theorem rowScale_ne_top (lam t : ℝ) : moments_rowScale lam t ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private theorem rowScale_div (lam : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    moments_rowScale lam t * (moments_rowScale lam (t - s))⁻¹ = moments_rowRatio lam t s := by
  have ht := hs.trans hst
  have hts := sub_pos.mpr hst
  rw [moments_rowScale, moments_rowScale, moments_rowRatio,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.sqrt_div ht.le]
  congr 1
  rw [← div_eq_mul_inv, mul_comm (Real.exp (-lam * s))]
  have he : Real.exp (-lam * t) = Real.exp (-lam * s) * Real.exp (-lam * (t - s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  field_simp

/-- The interaction term of the weighted Duhamel inequality: the first interaction at the time
`s`, followed by a row of norm at most `U / rowScale(t - s)`. -/
public theorem junction_interaction_row (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 4 ≤ l)
    (α : Plane) (lam : ℝ) (T : ℝ) (U : ℝ≥0∞)
    (hU : ∀ t, 0 < t → t ≤ T → ∀ x,
      moments_rowScale lam t * moments_relativeRow η d v l α T t x ≤ U)
    {t : ℝ} (htT : t ≤ T) (x : Plane) :
    moments_rowScale lam t * (∫⁻ s in Ioo 0 t, ∫⁻ z,
        ENNReal.ofReal (heatKernel (2 * s) (z - x - s • α)) *
        ENNReal.ofReal (periodize l (pairPotential η d v) z) *
        moments_relativeRow η d v l α T (t - s) z) ≤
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
  have hrow (s : ℝ) (hs : s ∈ Ioo 0 t) (z : Plane) :
      K s z ≤ (moments_rowScale lam (t - s))⁻¹ * U := by
    have hts := sub_pos.mpr hs.2
    have hu := hU (t - s) hts (by linarith [hs.1]) z
    have h0 := (rowScale_pos lam hts).ne'
    have htop := rowScale_ne_top lam (t - s)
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
    rw [← hA s, ← lintegral_const_mul _ hm₁, ← lintegral_const_mul _ hm₂,
      ← lintegral_const_mul _ hm₃]
    apply lintegral_mono
    intro z
    change moments_rowScale lam t * (P s z * V z * K s z) ≤ _
    rw [he]
    calc
      _ ≤ moments_rowScale lam t * (P s z * (ENNReal.ofReal v * ρ z) *
          ((moments_rowScale lam (t - s))⁻¹ * U)) := by gcongr; exact hrow s hs z
      _ = _ := by
        rw [← rowScale_div lam hs.1 hs.2]
        ac_rfl
  rw [← lintegral_const_mul _ hM.lintegral_prod_right']
  have hmA : Measurable (fun s => resolventHeatAverage η d l s (x + s • α)) :=
    (moments_heatAverage_measurable η l hd hl₀).comp
      (measurable_id.prodMk (measurable_const.add (measurable_id.smul measurable_const)))
  have hmAr : Measurable (fun s => moments_rowRatio lam t s * resolventHeatAverage η d l s
      (x + s • α)) := hratio.mul hmA
  rw [← lintegral_const_mul _ hmAr]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hmain)

private theorem junction_weighted_duhamel (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 4 ≤ l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {lam : ℝ} (hlam : 0 ≤ lam) {T : ℝ} (hT₄ : T ≤ 4) (U : ℝ≥0∞)
    (hU : ∀ t, 0 < t → t ≤ T → ∀ x,
      moments_rowScale lam t * moments_relativeRow η d v l α T t x ≤ U)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : Plane) :
    moments_rowScale lam t * moments_relativeRow η d v l α T t x ≤
      ENNReal.ofReal (5 * Real.sqrt T) +
      (ENNReal.ofReal v * U) * ∫⁻ s in Ioo 0 t, moments_rowRatio lam t s *
        resolventHeatAverage η d l s (x + s • α) := by
  have hC : moments_rowScale lam t * ENNReal.ofReal (5 * Real.sqrt T / Real.sqrt t) ≤
      ENNReal.ofReal (5 * Real.sqrt T) := by
    rw [moments_rowScale, ← ENNReal.ofReal_mul (by positivity)]
    have he' : Real.sqrt t * Real.exp (-lam * t) * (5 * Real.sqrt T / Real.sqrt t) =
        5 * Real.sqrt T * Real.exp (-lam * t) := by
      field_simp
    rw [he']
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hlam ht.le])))
  have hdD := moments_relativeRow_duhamel η hd hv hl hdl α ht htT (htT.trans hT₄) x
  refine (mul_le_mul' le_rfl hdD).trans ?_
  rw [mul_add]
  exact add_le_add hC (junction_interaction_row η hd hv hl α lam T U hU htT x)

private theorem junction_scaled_row_finite_bound (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 4 ≤ l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {lam : ℝ} (hlam : 0 ≤ lam) {T t : ℝ} (ht : 0 < t) (htT : t ≤ T) (ht₄ : t ≤ 4)
    (x : Plane) :
    moments_rowScale lam t * moments_relativeRow η d v l α T t x ≤
      ENNReal.ofReal (5 * Real.sqrt T * Real.exp (v * rescale d η.autocorr 0 * 4)) := by
  refine (mul_le_mul' le_rfl
    (moments_relativeRow_gaussian_bound η hd hv hl hdl α ht htT ht₄ x)).trans ?_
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

private theorem junction_scaled_row_contraction {u : ℝ≥0∞} (hu : u ≠ ⊤)
    {v c G : ℝ} (hG : 0 ≤ G) (hv : 0 < v) (hc : 0 < c) (hcv : c * v ≤ 1) (he :
      u ≤ ENNReal.ofReal G + ENNReal.ofReal v * u * ENNReal.ofReal (1 / v - c)) :
    ENNReal.ofReal v * u ≤ ENNReal.ofReal (G / c) := by
  have hcoef : 0 ≤ 1 / v - c := sub_nonneg.mpr ((le_div_iff₀ hv).mpr hcv)
  have hR : ENNReal.ofReal G + ENNReal.ofReal v * u * ENNReal.ofReal (1 / v - c) ≠ ⊤ := by
    finiteness
  have hh := ENNReal.toReal_mono hR he
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hv.le, ENNReal.toReal_ofReal hcoef,
    ENNReal.toReal_ofReal hG] at hh
  have hh' : v * u.toReal * (1 / v - c) = u.toReal - c * (v * u.toReal) := by
    field_simp
  rw [hh'] at hh
  have hm : v * u.toReal ≤ G / c := (le_div_iff₀ hc).mpr (by linarith)
  rw [← ENNReal.ofReal_toReal hu, ← ENNReal.ofReal_mul hv.le]
  exact ENNReal.ofReal_le_ofReal hm

/-- **The supremum `Υ` of the scaled rows, with a margin up to the time `T`.** If the weighted
time integral of the first interaction is at most `1/v - c` for all `t ≤ T`, then the supremum
`U` of `rowScale(t) · ‖k_t(x,·)‖` over `0 < t ≤ T` and `x` satisfies `v U ≤ 5√T / c`.

The step "`v Υ ≤ C/(1 + log(1/a))`" of the proof of Lemma 3.2 (with `c ≍ 1 + log(1/a)`). -/
public theorem junction_row_sup (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 < v) (hl : 4 ≤ l) (hdl : ENNReal.ofReal d ≤ l)
    (α : Plane) {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 < c) (hcv : c * v ≤ 1)
    {T : ℝ} (hT : 0 < T) (hT₄ : T ≤ 4)
    (hmarg : ∀ t : ℝ, 0 < t → t ≤ T →
        (∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-lam * s) *
          moments_rowEnvelope η d l s * Real.sqrt (t / (t - s)))) ≤
          ENNReal.ofReal (1 / v - c)) :
    ∃ U : ℝ≥0∞, (∀ t, 0 < t → t ≤ T → ∀ x,
      moments_rowScale lam t * moments_relativeRow η d v l α T t x ≤ U) ∧
      ENNReal.ofReal v * U ≤ ENNReal.ofReal (5 * Real.sqrt T / c) := by
  let U := ⨆ r : {r : ℝ // 0 < r ∧ r ≤ T}, ⨆ y : Plane,
    moments_rowScale lam r.1 * moments_relativeRow η d v l α T r.1 y
  have hU (r : ℝ) (hr : 0 < r) (hr₄ : r ≤ T) (y : Plane) :
      moments_rowScale lam r * moments_relativeRow η d v l α T r y ≤ U :=
    (le_iSup (fun y : Plane => moments_rowScale lam r * moments_relativeRow η d v l α T r y)
      y).trans (le_iSup (fun r : {r : ℝ // 0 < r ∧ r ≤ T} => ⨆ y : Plane,
        moments_rowScale lam r.1 * moments_relativeRow η d v l α T r.1 y) ⟨r, hr, hr₄⟩)
  have hUf : U ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le (fun r => iSup_le (fun y =>
      junction_scaled_row_finite_bound η hd hv.le hl hdl α hlam r.2.1 r.2.2
        (r.2.2.trans hT₄) y)))
  have hb (r : ℝ) (hr : 0 < r) (hrT : r ≤ T) (y : Plane) :
      (∫⁻ s in Ioo 0 r, moments_rowRatio lam r s *
        resolventHeatAverage η d l s (y + s • α)) ≤ ENNReal.ofReal (1 / v - c) := by
    refine le_trans ?_ (hmarg r hr hrT)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have H := moments_convolution_min hl η hd hs.1 hdl (y + s • α)
    refine (mul_le_mul' le_rfl H).trans_eq ?_
    change moments_rowRatio lam r s * ENNReal.ofReal (moments_rowEnvelope η d l s) = _
    rw [moments_rowRatio, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hsup : U ≤ ENNReal.ofReal (5 * Real.sqrt T) +
      ENNReal.ofReal v * U * ENNReal.ofReal (1 / v - c) :=
    iSup_le (fun r => iSup_le (fun y =>
      (junction_weighted_duhamel η hd hv.le hl hdl α hlam hT₄ U hU r.2.1 r.2.2 y).trans
        (add_le_add_right (mul_le_mul' le_rfl (hb r.1 r.2.1 r.2.2 y)) _)))
  exact ⟨U, hU, junction_scaled_row_contraction hUf (by positivity) hv hc hcv hsup⟩

end KPZ.SHF
