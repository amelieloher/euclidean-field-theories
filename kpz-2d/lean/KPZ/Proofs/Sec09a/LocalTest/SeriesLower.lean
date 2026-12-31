module

public import KPZ.Proofs.Sec09a.LocalTest.RelativeSeries
public import KPZ.Statements.Window
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec09a.LocalTest.SpanLaw
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Lower bounds for the terms of the relative kernel

Step 3 of the proof of Lemma 9.10. Starting inside the interaction disk,
a term has a lower bound given by the mass of its admissible gaps. Starting outside the
disk, the first heat kernel gives a separate positive factor.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

/-- A fixed lower bound for heat kernels on the first and last time segments. -/
@[expose] public noncomputable def heatLower : ℝ := (4 * Real.pi)⁻¹ * Real.exp (-200)

public theorem heatLower_pos : 0 < heatLower := by unfold heatLower; positivity

public theorem heatLower_le {s : ℝ} (hs₀ : 1 / 32 ≤ s) (hs₁ : s ≤ 1 / 4)
    {x : Plane} (hx : ‖x‖ ≤ 5) : heatLower ≤ heatKernel (2 * s) x := by
  have hs : 0 < s := (by norm_num : (0 : ℝ) < 1 / 32).trans_le hs₀
  unfold heatLower heatKernel
  have hp : (4 * Real.pi)⁻¹ ≤ (2 * Real.pi * (2 * s))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (show 0 ≤ 1 - s by linarith)]
  have he : Real.exp (-200) ≤ Real.exp (-(‖x‖ ^ 2) / (2 * (2 * s))) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity)).2
    have h := pow_le_pow_left₀ (norm_nonneg x) hx 2
    nlinarith
  exact mul_le_mul hp he (Real.exp_pos _).le (by positivity)

private theorem innerHeat_le {d s : ℝ} (hs : 0 < s) {x z : Plane}
    (hx : ‖x‖ ≤ d / 4) (hz : ‖z‖ ≤ d / 4) :
    (4 * Real.pi * s)⁻¹ * Real.exp (-(d ^ 2) / (16 * s)) ≤ heatKernel (2 * s) (z - x) := by
  have hd : 0 ≤ d / 2 := by linarith [norm_nonneg x]
  have hnorm : ‖z - x‖ ≤ d / 2 := (norm_sub_le _ _).trans (by linarith)
  have he : -(d ^ 2) / (16 * s) ≤ -(‖z - x‖ ^ 2) / (2 * (2 * s)) := by
    have h := pow_le_pow_left₀ (norm_nonneg (z - x)) hnorm 2
    have heq : -(d ^ 2) / (16 * s) = -((d / 2) ^ 2) / (2 * (2 * s)) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)
  have hcoef : 2 * Real.pi * (2 * s) = 4 * Real.pi * s := by ring
  rw [heatKernel, hcoef]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

private theorem lintegral_cut_gap {d v t : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (j : ℕ) :
    (∫⁻ s, gapSpan d v j (t - s - 1 / 32) ∂reducedGapMeasure d v) ≤
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (v / (4 * Real.pi * s) * Real.exp (-(d ^ 2) / (16 * s))) *
        gapSpan d v j (t - s - 1 / 32) := by
  let f := fun s : ℝ => gapSpan d v j (t - s - 1 / 32)
  let g := fun s : ℝ => ENNReal.ofReal (v / (4 * Real.pi * s) * Real.exp (-(d ^ 2) / (16 * s)))
  have hf : Measurable f := (gapSpan_measurable d v j).comp
    ((measurable_const.sub measurable_id).sub_const _)
  have hg : Measurable g := by dsimp [g]; fun_prop
  unfold reducedGapMeasure
  rw [lintegral_smul_measure, smul_eq_mul, gapMeasure, lintegral_withDensity_eq_lintegral_mul _ hg hf]
  have hc : (max 1 (gapMeasure d v univ))⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (le_max_left _ _)
  apply (mul_le_of_le_one_left' hc).trans
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_mono
  intro s
  by_cases hs : s ∈ Ioc (0 : ℝ) (1 / 8)
  · rw [indicator_of_mem hs]
    by_cases hst : s ∈ Ioo (0 : ℝ) t
    · rw [indicator_of_mem hst]
      exact le_rfl
    · have hts : t ≤ s := le_of_not_gt (fun h => hst ⟨hs.1, h⟩)
      rw [indicator_of_notMem hst]
      change g s * f s ≤ 0
      rw [show f s = 0 from gapSpan_eq_zero_of_neg hd hv j (by linarith), mul_zero]
  · rw [indicator_of_notMem hs]
    exact zero_le

/-- With both the starting point in the interaction disk and the endpoint in the bounded region,
the order-`j` term contains the admissible gap mass times the terminal heat lower bound. -/
private theorem relativeSeriesTerm_inside (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 ≤ v) (j : ℕ) {t : ℝ} (ht : t ≤ 1 / 4)
    {x y : Plane} (hx : ‖x‖ ≤ d / 4) (hy : ‖y‖ ≤ 4) :
    ENNReal.ofReal heatLower * gapSpan d v j (t - 1 / 32) ≤
      relativeSeriesTerm η d v ⊤ j t x y := by
  induction j generalizing t x with
  | zero =>
    by_cases h : 1 / 32 ≤ t
    · rw [gapSpan_zero_eq_one d v _ (sub_nonneg.mpr h), mul_one, relativeSeriesTerm]
      exact ENNReal.ofReal_le_ofReal (heatLower_le h ht
        ((norm_sub_le _ _).trans (by linarith)))
    · rw [gapSpan_eq_zero_of_neg hd hv 0 (sub_neg.mpr (lt_of_not_ge h)), mul_zero]
      exact zero_le
  | succ j ih =>
    let ρ := fun z => ENNReal.ofReal (rescale d η.autocorr z)
    let g := fun s : ℝ => gapSpan d v j (t - s - 1 / 32)
    let k := ENNReal.ofReal heatLower
    have hρ : Measurable ρ := (resolvent_continuous_rescale_autocorr η d).measurable.ennreal_ofReal
    have hρint : ∫⁻ z, ρ z = 1 := resolvent_lintegral_rescale_autocorr η hd
    rw [gapSpan_succ hd hv, relativeSeriesTerm]
    have he (s : ℝ) : t - 1 / 32 - s = t - s - 1 / 32 := by ring
    simp_rw [he, periodize_top]
    refine (mul_le_mul_right (lintegral_cut_gap hd hv j) k).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) t))]
      with s hs
    let D := ENNReal.ofReal (v / (4 * Real.pi * s) * Real.exp (-(d ^ 2) / (16 * s)))
    have hh : k * (D * g s) = ∫⁻ z, (D * (k * g s)) * ρ z := by
      rw [lintegral_const_mul _ hρ, hρint, mul_one]
      ac_rfl
    change k * (D * g s) ≤ _
    rw [hh]
    apply lintegral_mono
    intro z
    dsimp only
    by_cases hz : ‖z‖ ≤ d / 4
    · have hfirst : D * ρ z ≤ ENNReal.ofReal (heatKernel (2 * s) (z - x)) *
          ENNReal.ofReal (pairPotential η d v z) := by
        have hreal : v / (4 * Real.pi * s) * Real.exp (-(d ^ 2) / (16 * s)) ≤
            heatKernel (2 * s) (z - x) * v := by
          calc
            _ = (4 * Real.pi * s)⁻¹ * Real.exp (-(d ^ 2) / (16 * s)) * v := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (innerHeat_le hs.1 hx hz) hv
        have hheat := (KPZ.Foundations.HeightHeat.kernel_pos (mul_pos (by norm_num) hs.1 : 0 < 2
          * s) (z - x)).le
        change ENNReal.ofReal _ * ENNReal.ofReal (rescale d η.autocorr z) ≤ _
        rw [pairPotential, ENNReal.ofReal_mul hv, ← mul_assoc, ← ENNReal.ofReal_mul hheat]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal) _
      have ht' : t - s ≤ 1 / 4 := by linarith [hs.1]
      calc
        _ = (D * ρ z) * (k * g s) := by ac_rfl
        _ ≤ _ := mul_le_mul' hfirst (ih ht' hz)
    · have hzero : ρ z = 0 := by
        dsimp [ρ]
        rw [resolvent_rescale_autocorr_vanishes η hd (lt_of_not_ge hz), ENNReal.ofReal_zero]
      rw [hzero, mul_zero]
      exact zero_le

private theorem relativeSeriesTerm_first_visit (η : Mollifier) {Cw d v : ℝ} (hCw : 1 ≤ Cw)
    (hw : TwoSidedWindow Cw d v) (j : ℕ) (hj : (j : ℝ) * ((Cw + 1) * v) ≤ 1 / 4)
    {x y : Plane} (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) :
    ENNReal.ofReal (heatLower ^ 2 * v / 64) ≤ relativeSeriesTerm η d v ⊤ (j + 1) (1 / 4) x y := by
  let k := ENNReal.ofReal heatLower
  let ρ := fun z => ENNReal.ofReal (rescale d η.autocorr z)
  let A := Ioc (1 / 32 : ℝ) (1 / 16)
  have hρ : Measurable ρ := (resolvent_continuous_rescale_autocorr η d).measurable.ennreal_ofReal
  have hρint : ∫⁻ z, ρ z = 1 := resolvent_lintegral_rescale_autocorr η hw.d_pos
  have hsub : A ⊆ Ioo (0 : ℝ) (1 / 4) := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
  let c := k * ENNReal.ofReal v * (k * ENNReal.ofReal (1 / 2))
  have hc : ENNReal.ofReal (heatLower ^ 2 * v / 64) = ∫⁻ _ : ℝ in A, c := by
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    unfold c k
    rw [show (1 / 16 - 1 / 32 : ℝ) = 1 / 32 by norm_num]
    rw [← ENNReal.ofReal_mul (by positivity [heatLower_pos, hw.v_pos]),
      ← ENNReal.ofReal_mul (by positivity [heatLower_pos, hw.v_pos]),
      ← ENNReal.ofReal_mul (by positivity [heatLower_pos, hw.v_pos]),
      ← ENNReal.ofReal_mul (by positivity [heatLower_pos, hw.v_pos])]
    congr 1
    ring
  rw [hc, relativeSeriesTerm]
  simp only [periodize_top]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet A)] with s hs
  have hcont : ENNReal.ofReal (1 / 2 : ℝ) ≤ gapSpan d v j (1 / 4 - s - 1 / 32) :=
    (reducedGapMeasure_short_span hCw hw j hj).trans
      (gapSpan_mono d v j (by linarith [hs.2]))
  have hci : c = ∫⁻ z, (k * (ENNReal.ofReal v * ρ z)) * (k * ENNReal.ofReal (1 / 2)) := by
    calc
      _ = ∫⁻ z, c * ρ z := by rw [lintegral_const_mul _ hρ, hρint, mul_one]
      _ = _ := lintegral_congr fun _ => by unfold c; ac_rfl
  rw [hci]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases hz : ‖z‖ ≤ d / 4
  · have hheat : k ≤ ENNReal.ofReal (heatKernel (2 * s) (z - x)) :=
      ENNReal.ofReal_le_ofReal (heatLower_le hs.1.le (by linarith [hs.2])
        ((norm_sub_le _ _).trans (by linarith [hw.d_le_one])))
    have hinside := relativeSeriesTerm_inside η hw.d_pos hw.d_le_one hw.v_pos.le j
      (show 1 / 4 - s ≤ 1 / 4 by linarith [hs.1]) hz hy
    change k * (ENNReal.ofReal v * ENNReal.ofReal (rescale d η.autocorr z)) *
      (k * ENNReal.ofReal (1 / 2)) ≤ _
    rw [← ENNReal.ofReal_mul hw.v_pos.le, ← pairPotential]
    exact mul_le_mul' (mul_le_mul_left hheat _) ((mul_le_mul_right hcont k).trans hinside)
  · have hzero : ρ z = 0 := by
      dsimp [ρ]
      rw [resolvent_rescale_autocorr_vanishes η hw.d_pos (lt_of_not_ge hz), ENNReal.ofReal_zero]
    rw [hzero, mul_zero, mul_zero, zero_mul]
    exact zero_le

/-- Step 3 of Lemma 9.10. On the plane the relative kernel at duration one quarter exceeds
the free kernel by a positive constant uniform in the two-sided window, for bounded ends.
The torus case in the test uses the planar pair potential as a lower bound. -/
public theorem relativeKernel_local_lower (η : Mollifier) {Cw d v : ℝ} (hCw : 1 ≤ Cw)
    (hw : TwoSidedWindow Cw d v) {x y : Plane} (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) :
    ENNReal.ofReal (heatKernel (1 / 2) (y - x)) +
        ENNReal.ofReal (heatLower ^ 2 / (256 * (Cw + 1))) ≤
      relativeKernel η d v ⊤ 0 (1 / 4) x y := by
  let a := (Cw + 1) * v
  let N := ⌊1 / (4 * a)⌋₊ + 1
  let c := heatLower ^ 2 * v / 64
  have hc : 0 ≤ c := by dsimp [c]; positivity [hw.v_pos]
  have ha : 0 < a := by dsimp [a]; positivity [hw.v_pos]
  have hA : 0 < 4 * a := by positivity
  have hbound (j : ℕ) (hj : j ∈ Finset.range N) : (j : ℝ) * a ≤ 1 / 4 := by
    have hj' : j ≤ ⌊1 / (4 * a)⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h := (Nat.cast_le.mpr hj' : (j : ℝ) ≤ (⌊1 / (4 * a)⌋₊ : ℕ)).trans
      (Nat.floor_le (one_div_nonneg.mpr hA.le))
    calc
      _ ≤ (1 / (4 * a)) * a := mul_le_mul_of_nonneg_right h ha.le
      _ = _ := by field_simp [ha.ne']
  have hsum : (N : ℝ≥0∞) * ENNReal.ofReal c ≤
      ∑ j ∈ Finset.range N, relativeSeriesTerm η d v ⊤ (j + 1) (1 / 4) x y := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum (fun j hj => relativeSeriesTerm_first_visit η hCw hw j (hbound j hj) hx hy)
  have hcount : 1 / (4 * a) ≤ (N : ℝ) := by
    dsimp [N]
    exact_mod_cast (Nat.lt_floor_add_one (1 / (4 * a))).le
  have hcoef : heatLower ^ 2 / (256 * (Cw + 1)) ≤ (N : ℝ) * c := by
    calc
      _ = (1 / (4 * a)) * c := by
        dsimp [a, c]
        field_simp [hw.v_pos.ne', show Cw + 1 ≠ 0 by linarith]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount hc
  have hcoef' := (ENNReal.ofReal_le_ofReal hcoef)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast] at hcoef'
  have hs := relativeSeriesTerm_sum_le η hw.d_pos hw.v_pos.le (by simp : (0 : ℝ≥0∞) < ⊤)
    le_top N (by norm_num : (0 : ℝ) < 1 / 4) x y
  rw [Finset.sum_range_succ', relativeSeriesTerm] at hs
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at hs
  rw [add_comm] at hs
  exact (add_le_add_right (hcoef'.trans hsum) _).trans hs

end KPZ.LocalTest
