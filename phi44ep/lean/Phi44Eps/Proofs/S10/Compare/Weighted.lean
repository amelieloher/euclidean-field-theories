module

public import Phi44Eps.Defs.S10.Weights
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Weighted suprema: linear bounds, the forward and the backward integration

Paper `paper/phi44eps.tex`, lines 3694–3712 (the steps "integrate from `1` to `R`" and "integrate from `R` to `S`" of the proof of Proposition 10.5).

* `weightedSup_le`, `weightedSup_add_le`, `weightedSup_const_mul_le`: a pointwise linear bound gives the same bound for `‖·‖_w`.
* `weightedSup_gap`: the bound (e.fix.gap) with an exponent at most `-1/4` gives `‖F‖_w ≤ 5C (w(1) F(1) + ‖f‖_w)`.
* `weightedSup_backward`: for `R u' = A u + h` with `A ≥ 5/4` and `|u| ≤ 1` we have `‖u‖_w ≤ 4 ‖h‖_w + ‖R/S‖_w`.
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Compare

variable {θ : ℝ} {S : ℝ≥0∞} {w : ℝ → ℝ} {F G : ℝ → ℝ≥0∞}

theorem le_weightedSup {R : ℝ} (hR : R ∈ lengthWindow S) : ENNReal.ofReal (w R) * F R ≤ weightedSup S w F :=
  le_iSup₂ (f := fun R (_ : R ∈ lengthWindow S) => ENNReal.ofReal (w R) * F R) R hR

theorem weightedSup_le {B : ℝ≥0∞} (h : ∀ R ∈ lengthWindow S, ENNReal.ofReal (w R) * F R ≤ B) : weightedSup S w F ≤ B := iSup₂_le h

theorem weightedSup_mono (h : ∀ R ∈ lengthWindow S, F R ≤ G R) : weightedSup S w F ≤ weightedSup S w G :=
  weightedSup_le fun R hR => (mul_le_mul' le_rfl (h R hR)).trans (le_weightedSup hR)

theorem weightedSup_add_le : weightedSup S w (fun R => F R + G R) ≤ weightedSup S w F + weightedSup S w G :=
  weightedSup_le fun R hR => by
    rw [mul_add]
    exact add_le_add (le_weightedSup hR) (le_weightedSup hR)

theorem weightedSup_const_mul_le (c : ℝ≥0∞) : weightedSup S w (fun R => c * F R) ≤ c * weightedSup S w F :=
  weightedSup_le fun R hR => by
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl (le_weightedSup hR)

/-- `R^{-2}` in the weighted norm: at most `w(1)`. -/
theorem weightedSup_sq_le (hw : IsComparisonWeight θ S w) (hθ : θ ≤ 2) (hS : 1 < S) :
    weightedSup S w (fun R => ENNReal.ofReal (R ^ (-2 : ℝ))) ≤ ENNReal.ofReal (w 1) := by
  refine weightedSup_le fun R hR => ?_
  have h1 := one_mem_lengthWindow hS
  have hR0 : 0 < R := one_pos.trans_le hR.1
  have hw1 := hw.pos 1 h1
  rw [← ENNReal.ofReal_mul (hw.pos R hR).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := hw.le_rpow 1 h1 R hR hR.1
  rw [div_one, div_le_iff₀ hw1] at h2
  have h3 : R ^ θ ≤ R ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR.1 hθ
  calc w R * R ^ (-2 : ℝ) ≤ (R ^ (2 : ℝ) * w 1) * R ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right h3 hw1.le)) (Real.rpow_nonneg hR0.le _)
    _ = (R ^ (2 : ℝ) * R ^ (-2 : ℝ)) * w 1 := by ring
    _ = w 1 := by rw [← Real.rpow_add hR0]; norm_num

/-! ### Forward integration -/

private theorem lintegral_power_le {a R : ℝ} (ha : 1 / 5 ≤ a) (hR : 1 ≤ R) :
    ∫⁻ r in Ioc 1 R, ENNReal.ofReal ((R / r) ^ (-a) / r) ≤ ENNReal.ofReal 5 := by
  have ha0 : 0 < a := by linarith
  have hR0 : 0 < R := one_pos.trans_le hR
  have he (r : ℝ) (hr : r ∈ Ioc 1 R) : (R / r) ^ (-a) / r = R ^ (-a) * r ^ (a - 1) := by
    have hr0 : 0 < r := one_pos.trans hr.1
    rw [Real.div_rpow hR0.le hr0.le, Real.rpow_neg hr0.le, Real.rpow_sub_one hr0.ne', div_inv_eq_mul]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioc fun r hr => by rw [he r hr]]
  have hi : IntegrableOn (fun r : ℝ => R ^ (-a) * r ^ (a - 1)) (Ioc 1 R) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr =>
    mul_nonneg (Real.rpow_nonneg hR0.le _) (Real.rpow_nonneg (one_pos.trans hr.1).le _)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hR, integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow]
  have h1 : R ^ (-a) * ((R ^ a - 1) / a) = (1 - R ^ (-a)) / a := by
    rw [Real.rpow_neg hR0.le]
    have := (Real.rpow_pos_of_pos hR0 a).ne'
    field_simp
  rw [h1, div_le_iff₀ ha0]
  have := Real.rpow_nonneg hR0.le (-a)
  linarith

/-- **Forward integration.** -/
theorem weightedSup_gap (hw : IsComparisonWeight θ S w) (hθ : θ ≤ 1 / 100) (hS : 1 < S) {κ C : ℝ} (hκ : κ ≤ -(1 / 4)) (hC : 0 ≤ C)
    (h : ∀ R ∈ lengthWindow S, F R ≤ ENNReal.ofReal (C * R ^ κ) * F 1 + ENNReal.ofReal C * ∫⁻ r in Ioc 1 R, ENNReal.ofReal ((R / r) ^ κ / r) * G r) :
    weightedSup S w F ≤ ENNReal.ofReal (5 * C) * (ENNReal.ofReal (w 1) * F 1 + weightedSup S w G) := by
  refine weightedSup_le fun R hR => ?_
  have h1 := one_mem_lengthWindow hS
  have hR0 : 0 < R := one_pos.trans_le hR.1
  have hmem (r : ℝ) (hr : r ∈ Ioc 1 R) : r ∈ lengthWindow S := ⟨hr.1.le, (ENNReal.ofReal_le_ofReal hr.2).trans_lt hR.2⟩
  have hstep (r : ℝ) (hr1 : 1 ≤ r) (hrS : r ∈ lengthWindow S) (hrR : r ≤ R) : w R * (R / r) ^ κ ≤ (R / r) ^ (-(1 / 5) : ℝ) * w r := by
    have hr0 : 0 < r := one_pos.trans_le hr1
    have h2 := hw.le_rpow r hrS R hR hrR
    rw [div_le_iff₀ (hw.pos r hrS)] at h2
    have h3 : 1 ≤ R / r := (one_le_div hr0).2 hrR
    calc w R * (R / r) ^ κ ≤ ((R / r) ^ θ * w r) * (R / r) ^ κ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _)
      _ = (R / r) ^ (θ + κ) * w r := by rw [Real.rpow_add (by positivity)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h3 (by linarith)) (hw.pos r hrS).le
  refine (mul_le_mul' le_rfl (h R hR)).trans ?_
  rw [mul_add, mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (hw.pos R hR).le, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h2 := hstep 1 le_rfl h1 hR.1
    rw [div_one] at h2
    have h3 : R ^ (-(1 / 5) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR.1 (by norm_num)
    have h4 := (hw.pos 1 h1).le
    calc w R * (C * R ^ κ) = C * (w R * R ^ κ) := by ring
      _ ≤ C * (1 * w 1) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h3 h4)) hC
      _ ≤ 5 * C * w 1 := by nlinarith [mul_nonneg hC h4]
  · rw [mul_left_comm, ENNReal.ofReal_mul (by norm_num), mul_comm (ENNReal.ofReal 5), mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ r in Ioc 1 R, ENNReal.ofReal (w R) * (ENNReal.ofReal ((R / r) ^ κ / r) * G r)
        ≤ ∫⁻ r in Ioc 1 R, ENNReal.ofReal ((R / r) ^ (-(1 / 5) : ℝ) / r) * weightedSup S w G := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
          have hr0 : 0 < r := one_pos.trans hr.1
          refine le_trans ?_ (mul_le_mul' le_rfl (le_weightedSup (hmem r hr)))
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (hw.pos R hR).le, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have h2 := hstep r hr.1.le (hmem r hr) hr.2
          calc w R * ((R / r) ^ κ / r) = (w R * (R / r) ^ κ) / r := by ring
            _ ≤ ((R / r) ^ (-(1 / 5) : ℝ) * w r) / r := div_le_div_of_nonneg_right h2 hr0.le
            _ = _ := by ring
      _ ≤ ENNReal.ofReal 5 * weightedSup S w G := by
          rw [lintegral_mul_const _ (by fun_prop)]
          exact mul_le_mul' (lintegral_power_le le_rfl hR.1) le_rfl

/-! ### Backward integration -/

/-- One-sided bound: `u R ≤ (R/r) |u r| + 4 M'`, if `|h t| ≤ M' t/R` on `[R,r]`. -/
private theorem backward_one {R r M' : ℝ} (hR : 0 < R) (hr : R ≤ r) (hM : 0 ≤ M') {u A h : ℝ → ℝ} (hu : ∀ t ∈ Icc R r, HasDerivAt u (t⁻¹ * (A t * u t + h t)) t)
    (hA : ∀ t ∈ Icc R r, 5 / 4 ≤ A t) (hh : ∀ t ∈ Icc R r, |h t| ≤ M' * (t / R)) : u R ≤ R / r * |u r| + 4 * M' := by
  have hr0 : 0 < r := hR.trans_le hr
  refine le_of_forall_pos_le_add fun η hη => ?_
  set N := M' + η / 4 with hN
  have hN0 : 0 < N := by positivity
  set φ : ℝ → ℝ := fun t => (t / r) ^ (5 / 4 : ℝ) * |u r| + 4 * N * (t / R) with hφ
  have hφ' (t : ℝ) (ht : 0 < t) : HasDerivAt φ (t⁻¹ * (5 / 4 * ((t / r) ^ (5 / 4 : ℝ) * |u r|) + 4 * N * (t / R))) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s / r) ^ (5 / 4 : ℝ)) (t⁻¹ * (5 / 4 * (t / r) ^ (5 / 4 : ℝ))) t := by
      have h2 := ((hasDerivAt_id t).div_const r).rpow_const (p := 5 / 4) (Or.inl (by simp only [id]; positivity))
      refine h2.congr_deriv ?_
      simp only [id]
      rw [Real.rpow_sub_one (by positivity)]
      field_simp
    have h3 := (h1.mul_const |u r|).add (((hasDerivAt_id t).div_const R).const_mul (4 * N))
    refine h3.congr_deriv ?_
    field_simp
  have key : ∀ s ∈ Icc (-r) (-R), u (-s) ≤ φ (-s) := by
    have hm (s : ℝ) (hs : s ∈ Icc (-r) (-R)) : -s ∈ Icc R r := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine image_le_of_deriv_right_lt_deriv_boundary' (f' := fun s => -((-s)⁻¹ * (A (-s) * u (-s) + h (-s))))
      (B' := fun s => -((-s)⁻¹ * (5 / 4 * ((-s / r) ^ (5 / 4 : ℝ) * |u r|) + 4 * N * (-s / R)))) ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun s hs => ((hu _ (hm s hs)).continuousAt.comp continuousAt_neg).continuousWithinAt
    · intro s hs
      have h1 : HasDerivAt (fun s => u (-s)) (((-s)⁻¹ * (A (-s) * u (-s) + h (-s))) * -1) s :=
        HasDerivAt.comp s (hu _ (hm s ⟨hs.1, hs.2.le⟩)) (hasDerivAt_neg s)
      exact (h1.congr_deriv (mul_neg_one _)).hasDerivWithinAt
    · simp only [hφ, neg_neg, div_self hr0.ne', Real.one_rpow, one_mul]
      have : 0 ≤ 4 * N * (r / R) := by positivity
      linarith [le_abs_self (u r)]
    · exact fun s hs => ((hφ' _ (hR.trans_le (hm s hs).1)).continuousAt.comp continuousAt_neg).continuousWithinAt
    · intro s hs
      have h1 : HasDerivAt (fun s => φ (-s)) (((-s)⁻¹ * (5 / 4 * ((-s / r) ^ (5 / 4 : ℝ) * |u r|) + 4 * N * (-s / R))) * -1) s :=
        HasDerivAt.comp s (hφ' _ (hR.trans_le (hm s ⟨hs.1, hs.2.le⟩).1)) (hasDerivAt_neg s)
      exact (h1.congr_deriv (mul_neg_one _)).hasDerivWithinAt
    · intro s hs heq
      have hs' := hm s ⟨hs.1, hs.2.le⟩
      set t := -s with ht
      have ht0 : 0 < t := hR.trans_le hs'.1
      refine neg_lt_neg (mul_lt_mul_of_pos_left ?_ (inv_pos.2 ht0))
      rw [heq]
      have h1 : 0 ≤ (t / r) ^ (5 / 4 : ℝ) * |u r| := mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)
      have h2 : 0 < N * (t / R) := by positivity
      have h3 := (abs_le.1 (hh t hs')).1
      have h4 : M' * (t / R) < N * (t / R) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      have h5 : φ t = (t / r) ^ (5 / 4 : ℝ) * |u r| + 4 * N * (t / R) := rfl
      have h6 : 5 / 4 * φ t ≤ A t * φ t := mul_le_mul_of_nonneg_right (hA t hs') (by rw [h5]; linarith)
      rw [h5] at h6 ⊢
      linarith
  have h1 := key (-R) ⟨by linarith, le_rfl⟩
  rw [neg_neg] at h1
  refine h1.trans ?_
  simp only [hφ, div_self hR.ne', mul_one]
  have h2 : (R / r) ^ (5 / 4 : ℝ) ≤ R / r := by
    have := Real.rpow_le_rpow_of_exponent_ge (x := R / r) (by positivity) ((div_le_one hr0).2 hr) (show (1 : ℝ) ≤ 5 / 4 by norm_num)
    rwa [Real.rpow_one] at this
  have := mul_le_mul_of_nonneg_right h2 (abs_nonneg (u r))
  linarith

/-- **Backward integration** from the end of the window. -/
theorem weightedSup_backward (hw : IsComparisonWeight θ S w) {u A h : ℝ → ℝ} (hu : ∀ R ∈ lengthWindow S, HasDerivAt u (R⁻¹ * (A R * u R + h R)) R)
    (hA : ∀ R ∈ lengthWindow S, 5 / 4 ≤ A R) (hb : ∀ R ∈ lengthWindow S, |u R| ≤ 1) :
    weightedSup S w (fun R => ENNReal.ofReal |u R|) ≤ 4 * weightedSup S w (fun R => ENNReal.ofReal |h R|) + weightedSup S w fun R => ENNReal.ofReal R / S := by
  by_cases hM : weightedSup S w (fun R => ENNReal.ofReal |h R|) = ⊤
  · rw [hM, ENNReal.mul_top (by norm_num), top_add]; exact le_top
  set M := (weightedSup S w fun R => ENNReal.ofReal |h R|).toReal with hMdef
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hMe : weightedSup S w (fun R => ENNReal.ofReal |h R|) = ENNReal.ofReal M := (ENNReal.ofReal_toReal hM).symm
  have hh (t : ℝ) (ht : t ∈ lengthWindow S) : w t * |h t| ≤ M := by
    have h1 := le_weightedSup (w := w) (F := fun R => ENNReal.ofReal |h R|) ht
    rw [hMe, ← ENNReal.ofReal_mul (hw.pos t ht).le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hM0).1 h1
  refine weightedSup_le fun R hR => ?_
  have hR0 : 0 < R := one_pos.trans_le hR.1
  have hwR := hw.pos R hR
  have key (r : ℝ) (hr : R ≤ r) (hrS : ENNReal.ofReal r < S) : w R * |u R| ≤ w R * (R / r) + 4 * M := by
    have hr0 : 0 < r := hR0.trans_le hr
    have hm (t : ℝ) (ht : t ∈ Icc R r) : t ∈ lengthWindow S := ⟨hR.1.trans ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hrS⟩
    have hh' (t : ℝ) (ht : t ∈ Icc R r) : |h t| ≤ M / w R * (t / R) := by
      have ht0 : 0 < t := hR0.trans_le ht.1
      have h1 := hw.div_le R hR t (hm t ht) ht.1
      have hwt := hw.pos t (hm t ht)
      rw [div_le_div_iff₀ ht0 hwR] at h1
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith [hh t (hm t ht), abs_nonneg (h t), mul_le_mul_of_nonneg_left h1 (abs_nonneg (h t))]
    have h1 := backward_one hR0 hr (div_nonneg hM0 hwR.le) (fun t ht => hu t (hm t ht)) (fun t ht => hA t (hm t ht)) hh'
    have h2 := backward_one (u := fun t => -u t) (h := fun t => -h t) (A := A) hR0 hr (div_nonneg hM0 hwR.le)
      (fun t ht => ((hu t (hm t ht)).neg).congr_deriv (by ring)) (fun t ht => hA t (hm t ht)) fun t ht => by rw [abs_neg]; exact hh' t ht
    rw [abs_neg] at h2
    have h3 : R / r * |u r| ≤ R / r := mul_le_of_le_one_right (by positivity) (hb r (hm r ⟨hr, le_rfl⟩))
    have h4 : |u R| ≤ R / r + 4 * (M / w R) := abs_le.2 ⟨by linarith, by linarith⟩
    calc w R * |u R| ≤ w R * (R / r + 4 * (M / w R)) := mul_le_mul_of_nonneg_left h4 hwR.le
      _ = _ := by field_simp
  have h4 : (4 : ℝ≥0∞) * ENNReal.ofReal M = ENNReal.ofReal (4 * M) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [hMe, h4, add_comm]
  refine le_trans ?_ (add_le_add (le_weightedSup hR) le_rfl)
  rw [← ENNReal.ofReal_mul hwR.le]
  rcases eq_or_ne S ⊤ with rfl | hS
  · rw [ENNReal.div_top, mul_zero, zero_add]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht : Tendsto (fun r => w R * (R / r) + 4 * M) atTop (𝓝 (w R * 0 + 4 * M)) :=
      ((tendsto_const_nhds.div_atTop tendsto_id).const_mul _).add_const _
    rw [mul_zero, zero_add] at ht
    exact ge_of_tendsto ht ((eventually_ge_atTop R).mono fun r hr => key r hr ENNReal.ofReal_lt_top)
  · have hs : S = ENNReal.ofReal S.toReal := (ENNReal.ofReal_toReal hS).symm
    have hRs : R < S.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hR0.le hS).1 hR.2
    rw [hs, ← ENNReal.ofReal_div_of_pos (hR0.trans hRs), ← ENNReal.ofReal_mul hwR.le, ← ENNReal.ofReal_add (by have := hR0.trans hRs; positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht : Tendsto (fun r => w R * (R / r) + 4 * M) (𝓝[<] S.toReal) (𝓝 (w R * (R / S.toReal) + 4 * M)) :=
      (((tendsto_const_nhds.div tendsto_id (hR0.trans hRs).ne').const_mul _).add_const _).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hRs] with r hr
    exact key r hr.1.le ((ENNReal.ofReal_lt_iff_lt_toReal (hR0.trans hr.1).le hS).2 hr.2)

end Phi44Eps.Proofs.Compare
