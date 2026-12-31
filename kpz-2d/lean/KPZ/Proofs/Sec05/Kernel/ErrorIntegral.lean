module

public import KPZ.Proofs.Sec05.Kernel.BridgeGeometry
public import KPZ.Proofs.Sec05.Kernel.CouplingIntegrals
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Integrable error terms for half of the bridge

The region where the bridge width is below the cutoff has length at most `2*d²`.
Above the cutoff, the quadratic coupling and the cutoff error integrate to order
`u`, as in Step 3 of the proof of Proposition 5.6.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace KPZ.Kernel

private theorem inv_sq_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in a..b, 1 / s ^ 2) = 1 / a - 1 / b := by
  have hh (s : ℝ) (hs : s ∈ uIcc a b) : 0 < s := ha.trans_le ((uIcc_of_le hab) ▸ hs).1
  have hD (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivAt (fun t : ℝ => -(1 / t)) (1 / s ^ 2) s := by
    simpa only [one_div, zero_sub, neg_neg] using (hasDerivAt_inv (hh s hs).ne').const_sub 0
  have hC : ContinuousOn (fun s : ℝ => 1 / s ^ 2) (uIcc a b) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun s hs => pow_ne_zero _ (hh s hs).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hC.intervalIntegrable]
  abel

/-- A single envelope bounds both the small-width rate and the form errors. -/
public theorem exists_error_envelope {η : Mollifier} {u₀ d v T : ℝ}
    (hw : WeakCoupling η u₀ d v) (hdT : d ^ 2 ≤ T) (hT₁ : T ≤ 1) {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hscale : ∀ r ∈ Icc d 1, WeakCoupling η u₀ (d / r) v ∧
      referenceCoupling η (d / r) v * gammaFactor η d v r = referenceCoupling η d v) :
    ∃ E : ℝ → ℝ, IntegrableOn E (Ioc 0 (T / 2)) ∧
      (∀ s ∈ Ioc 0 (T / 2), 0 ≤ E s) ∧
      (∀ s ∈ Ioc 0 (T / 2), width T s < d → B * v / d ^ 2 ≤ E s) ∧
      (∀ s ∈ Ioc 0 (T / 2), d ≤ width T s →
        let r := width T s
        let ur := referenceCoupling η (d / r) v
        (C * ur ^ 2 + C * ur * d ^ 2 / r ^ 2) / (2 * r ^ 2) ≤ E s) ∧
      (∫ s in Ioc 0 (T / 2), E s) ≤ (2 * B + C * (4 * Real.pi + 2)) * referenceCoupling η d v := by
  let u := referenceCoupling η d v
  let a := d ^ 2
  let I := Ioc (0 : ℝ) (T / 2)
  let J := Ioc (0 : ℝ) (min (T / 2) (2 * a))
  let S := Ioc a (T / 2)
  let e (s : ℝ) := runningCoupling u s ^ 2 / (4 * Real.pi * s)
  let f (s : ℝ) := 1 / s ^ 2
  let M := J.indicator (fun _ : ℝ => B * v / a)
  let N := S.indicator (fun s => (4 * Real.pi * C) * e s + (2 * C * u * a) * f s)
  have hu : 0 < u := hw.coupling_pos
  have hv := hw.v_pos
  have ha : 0 < a := sq_pos_of_pos hw.d_pos
  have hT := ha.trans_le hdT
  have hhalf : T / 2 ≤ T := by linarith only [hT]
  have hJ : J ⊆ I := Ioc_subset_Ioc_right (min_le_left _ _)
  have hS : S ⊆ I := Ioc_subset_Ioc_left ha.le
  have hcont : uIcc a T ⊆ Ioc 0 1 := by
    rw [uIcc_of_le hdT]
    exact fun _ h => ⟨ha.trans_le h.1, h.2.trans hT₁⟩
  have hei : IntegrableOn e (Ioc a T) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hdT).1
    ((((continuousOn_runningCoupling hu).mono hcont).pow 2 |>.div
      (continuous_const.mul continuous_id).continuousOn
      (fun s hs => mul_ne_zero (by positivity) (hcont hs).1.ne')).intervalIntegrable)
  have hfi : IntegrableOn f (Ioc a T) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hdT).1
    ((continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun s hs => pow_ne_zero _ (hcont hs).1.ne')).intervalIntegrable)
  have hMi : Integrable M := (integrable_indicator_iff measurableSet_Ioc).2 (by
    have : IsFiniteMeasure (volume.restrict J) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact integrable_const _)
  have hNi : Integrable N := (integrable_indicator_iff measurableSet_Ioc).2 <|
    ((hei.mono_set (Ioc_subset_Ioc_right hhalf)).const_mul _).add
      ((hfi.mono_set (Ioc_subset_Ioc_right hhalf)).const_mul _)
  have hMn (s : ℝ) : 0 ≤ M s :=
    indicator_nonneg (fun _ _ => div_nonneg (mul_nonneg hB hv.le) ha.le) _
  have hEn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ e s := div_nonneg (sq_nonneg _) (by positivity)
  have hFn (s : ℝ) : 0 ≤ f s := by dsimp only [f]; positivity
  have hNn (s : ℝ) : 0 ≤ N s := indicator_nonneg
    (fun s hs => add_nonneg (mul_nonneg (by positivity) (hEn s (ha.trans hs.1).le))
      (mul_nonneg (by positivity) (hFn s))) _
  refine ⟨M + N, hMi.integrableOn.add hNi.integrableOn,
    fun s _ => add_nonneg (hMn s) (hNn s), ?_, ?_, ?_⟩
  · intro s hs hsd
    have hh := half_le_width_sq hT hs.1.le hs.2
    have hlt : width T s ^ 2 < a := pow_lt_pow_left₀ hsd (width_nonneg T s) (by decide : 2 ≠ 0)
    have hmem : s ∈ J := ⟨hs.1, le_min hs.2 (by linarith only [hh, hlt])⟩
    have hEq : M s = B * v / a := indicator_of_mem hmem _
    rw [Pi.add_apply, hEq]
    exact le_add_of_nonneg_right (hNn s)
  · intro s hs hsd
    dsimp only
    let r := width T s
    let ur := referenceCoupling η (d / r) v
    have hsT : s < T := hs.2.trans_lt (by linarith only [hT])
    have hrs := half_le_width_sq hT hs.1.le hs.2
    have hr := width_pos hs.1 hsT
    have hr₂ : r ^ 2 < s := by
      change width T s ^ 2 < s
      rw [width_sq hT hs.1.le hsT.le, div_lt_iff₀ hT]
      nlinarith only [sq_pos_of_pos hs.1]
    have has : a < s := (pow_le_pow_left₀ hw.d_pos.le hsd 2).trans_lt hr₂
    have hs₁ := hsT.le.trans hT₁
    have hN : N s = (4 * Real.pi * C) * e s + (2 * C * u * a) * f s :=
      indicator_of_mem (show s ∈ S from ⟨has, hs.2⟩) _
    obtain ⟨hur, hΓ⟩ := hscale r ⟨hsd, (width_le_half hT hT₁).trans (by norm_num)⟩
    have hurU := coupling_width_le hw hsd (Real.le_sqrt_of_sq_le hr₂.le) hs₁ hΓ
    have hurle := hurU.trans (runningCoupling_le hu.le hs.1 hs₁)
    have hu₂ : ur ^ 2 ≤ runningCoupling u s ^ 2 :=
      pow_le_pow_left₀ hur.coupling_pos.le hurU 2
    have hsden : s ≤ 2 * r ^ 2 := by linarith only [hrs]
    have h0 : (C * ur ^ 2) / (2 * r ^ 2) ≤ (4 * Real.pi * C) * e s := by
      calc
        _ ≤ C * runningCoupling u s ^ 2 / s :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hu₂ hC) hs.1 hsden
        _ = _ := by dsimp only [e]; field_simp [Real.pi_ne_zero, hs.1.ne']
    have h1 : (C * ur * a / r ^ 2) / (2 * r ^ 2) ≤ (2 * C * u * a) * f s := by
      have hh : 0 < r ^ 2 := by positivity
      have hs' : 0 < s := hs.1
      calc
        _ = (C * ur * a) / (2 * (r ^ 2) ^ 2) := by ring
        _ ≤ (C * u * a) / (2 * (s / 2) ^ 2) := by
          exact div_le_div₀ (show 0 ≤ C * u * a by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hurle hC) ha.le)
            (show 0 < 2 * (s / 2) ^ 2 by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrs 2) (by norm_num))
        _ = _ := by dsimp only [f]; field_simp [hs'.ne']
    change (C * ur ^ 2 + C * ur * a / r ^ 2) / (2 * r ^ 2) ≤ M s + N s
    rw [add_div, hN]
    have hh := add_le_add h0 h1
    exact hh.trans (le_add_of_nonneg_left (hMn s))
  · have hmval : (∫ s in I, M s) ≤ 2 * B * v := by
      dsimp only [M]
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hJ, integral_const, Measure.real,
        Measure.restrict_apply_univ]
      have hvol : volume J = ENNReal.ofReal (min (T / 2) (2 * a)) := by
        dsimp only [J]
        rw [Real.volume_Ioc, sub_zero]
      rw [hvol, ENNReal.toReal_ofReal (le_min (by positivity) (by positivity)), smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by
        field_simp [ha.ne'])
    have hEval : (∫ s in S, e s) ≤ u := by
      apply (setIntegral_mono_set hei ((ae_restrict_mem measurableSet_Ioc).mono
        fun s hs => hEn s (ha.trans hs.1).le) (Ioc_subset_Ioc_right hhalf).eventuallySubset).trans
      rw [← intervalIntegral.integral_of_le hdT, runningCoupling_sq_integral hu ha hdT hT₁]
      exact (sub_le_self _ (runningCoupling_pos hu ha (hdT.trans hT₁)).le).trans
        (runningCoupling_le hu.le hT hT₁)
    have hFval : (∫ s in S, f s) ≤ 1 / a := by
      apply (setIntegral_mono_set hfi (ae_of_all _ hFn)
        (Ioc_subset_Ioc_right hhalf).eventuallySubset).trans
      rw [← intervalIntegral.integral_of_le hdT]
      change (∫ s in a..T, 1 / s ^ 2) ≤ _
      rw [inv_sq_integral ha hdT]
      exact sub_le_self _ (by positivity)
    have hnval : (∫ s in I, N s) ≤ (4 * Real.pi * C) * u + 2 * C * u := by
      dsimp only [N]
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hS]
      have he := integral_add ((hei.mono_set (Ioc_subset_Ioc_right hhalf)).const_mul (4 * Real.pi * C))
        ((hfi.mono_set (Ioc_subset_Ioc_right hhalf)).const_mul (2 * C * u * a))
      rw [he, integral_const_mul, integral_const_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left hEval (by positivity))
        (mul_le_mul_of_nonneg_left hFval (by positivity))).trans_eq (by
          field_simp [ha.ne'])
    change (∫ s in I, (M + N) s) ≤ (2 * B + C * (4 * Real.pi + 2)) * u
    have he := integral_add (hMi.integrableOn (s := I)) (hNi.integrableOn (s := I))
    change (∫ s in I, (M + N) s) = _ at he
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (strength_le hw) (show 0 ≤ 2 * B by positivity)
    exact (add_le_add (hmval.trans hh) hnval).trans_eq (by ring)

end KPZ.Kernel
