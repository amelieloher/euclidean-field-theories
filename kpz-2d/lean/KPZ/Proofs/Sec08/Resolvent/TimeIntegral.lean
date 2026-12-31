module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Time integrals for the resolvent and point-source estimate

The bounds use the splits in Steps 2 and 3 of the proof of Lemma 8.4.
-/

open MeasureTheory Set Real
open scoped ENNReal Interval

namespace KPZ

private theorem resolvent_time_Ioo_const {a b k : ℝ} (hk : 0 ≤ k) :
    (∫⁻ _ in Ioo a b, ENNReal.ofReal k) = ENNReal.ofReal (k * (b - a)) := by
  rw [setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul hk]

private theorem resolvent_time_Ioo_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ s in Ioo a b, ENNReal.ofReal (s⁻¹)) = ENNReal.ofReal (Real.log (b / a)) := by
  have hint : IntervalIntegrable (fun s : ℝ => s⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_id.inv₀ fun s hs => (ha.trans_le hs.1).ne'
  have hn : 0 ≤ᵐ[volume.restrict (Ioo a b)] (fun s : ℝ => s⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact inv_nonneg.mpr (ha.trans hs.1).le
  have hint' : IntegrableOn (fun s : ℝ => s⁻¹) (Ioo a b) := hint.1.mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint' hn, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

private theorem resolvent_time_exp {lam c : ℝ} (hlam : 0 < lam) :
    (∫⁻ s in Ioi c, ENNReal.ofReal (Real.exp (-lam * s))) =
      ENNReal.ofReal (Real.exp (-lam * c) / lam) := by
  have hi := integrableOn_exp_mul_Ioi (a := -lam) (c := c) (neg_neg_of_pos hlam)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
    integral_exp_mul_Ioi (neg_neg_of_pos hlam)]
  simp

private theorem resolvent_time_weight {t : ℝ} (ht : 0 < t) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.sqrt (t / (t - s)))) = ENNReal.ofReal (2 * t) := by
  let f : ℝ → ℝ := fun u => u ^ (-(1 / 2) : ℝ)
  let k := Real.sqrt t
  have hpow : -1 < (-(1 / 2) : ℝ) := by norm_num
  have hi : IntervalIntegrable f volume 0 t := intervalIntegral.intervalIntegrable_rpow' hpow
  have hc : IntervalIntegrable (fun s => k * f (t - s)) volume 0 t := by
    have h := hi.comp_sub_left t
    rw [sub_zero, sub_self] at h
    exact h.symm.const_mul k
  have he (s : ℝ) (hs : s ∈ Ioo 0 t) :
      Real.sqrt (t / (t - s)) = k * f (t - s) := by
    rw [Real.sqrt_div ht.le, div_eq_mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [hs.2])]
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] (fun s => k * f (t - s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [← he s hs]
    positivity
  calc
    _ = ∫⁻ s in Ioo 0 t, ENNReal.ofReal (k * f (t - s)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using congrArg _ (he s hs)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hc.1.mono_set Ioo_subset_Ioc_self) hn,
        restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left,
        sub_self, sub_zero, integral_rpow (Or.inl hpow)]
      simp only [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow, k]
      congr 1
      rw [div_eq_mul_inv, ← mul_assoc, ← sq, Real.sq_sqrt ht.le]
      ring

private theorem resolvent_time_split {f : ℝ → ℝ≥0∞} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∫⁻ s in Ioo a c, f s) = (∫⁻ s in Ioo a b, f s) + ∫⁻ s in Ioo b c, f s := by
  rw [restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc,
    ← Ioc_union_Ioc_eq_Ioc hab hbc, lintegral_union measurableSet_Ioc]
  exact disjoint_left.2 fun s hs₁ hs₂ => (not_lt_of_ge hs₁.2) hs₂.1

private theorem resolvent_time_split_Ioi {f : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ s in Ioi a, f s) = (∫⁻ s in Ioo a b, f s) + ∫⁻ s in Ioi b, f s := by
  rw [restrict_Ioo_eq_restrict_Ioc, ← Ioc_union_Ioi_eq_Ioi hab,
    lintegral_union measurableSet_Ioi]
  exact disjoint_left.2 fun s hs₁ hs₂ => (not_lt_of_ge hs₁.2) hs₂

private theorem resolvent_time_weight_le {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t / 2) (ht : 0 < t) :
    Real.sqrt (t / (t - s)) ≤ 1 + 2 * s / t := by
  have hp : 0 < t - s := by linarith
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), div_le_iff₀ hp]
  have hs₁ : 0 ≤ 2 * s / t := by positivity
  have hs₂ : (1 + 2 * s / t) ^ 2 ≥ 1 + 2 * s / t := by nlinarith
  calc
    t ≤ (1 + 2 * s / t) * (t - s) := by
      rw [show (1 + 2 * s / t) * (t - s) = t + s * (1 - 2 * s / t) by field_simp; ring]
      have h' : (0 : ℝ) ≤ 1 - 2 * s / t := by
        rw [sub_nonneg, div_le_iff₀ ht]
        linarith
      exact le_add_of_nonneg_right (mul_nonneg hs h')
    _ ≤ _ := by gcongr

public theorem resolvent_weighted_time_le_cutoff {b : ℝ → ℝ} {D lam t : ℝ}
    (hD : 0 ≤ D) (hlam : 0 < lam) (ht : 0 < t) (hb : ∀ s ∈ Ioo 0 t, b s ≤ D) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal
      (Real.exp (-lam * s) * b s * Real.sqrt (t / (t - s)))) ≤ ENNReal.ofReal (6 * D / lam) := by
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal
    (Real.exp (-lam * s) * b s * Real.sqrt (t / (t - s)))
  change (∫⁻ s in Ioo 0 t, f s) ≤ _
  rw [resolvent_time_split (show 0 ≤ t / 2 by positivity) (show t / 2 ≤ t by linarith)]
  have hearly : (∫⁻ s in Ioo 0 (t / 2), f s) ≤ ENNReal.ofReal (2 * D / lam) := by
    calc
      _ ≤ ∫⁻ s in Ioo 0 (t / 2), ENNReal.ofReal (2 * D * Real.exp (-lam * s)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hwt := resolvent_time_weight_le hs.1.le hs.2.le ht
        have hratio : 2 * s / t ≤ 1 := (div_le_iff₀ ht).2 (by linarith [hs.2])
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ Real.exp (-lam * s) * D * Real.sqrt (t / (t - s)) := by
            gcongr
            exact hb s ⟨hs.1, by linarith [hs.2]⟩
          _ ≤ Real.exp (-lam * s) * D * 2 := by gcongr; linarith
          _ = _ := by ring
      _ ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (2 * D * Real.exp (-lam * s)) :=
        lintegral_mono' (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) le_rfl
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul (show 0 ≤ 2 * D by positivity)]
        rw [lintegral_const_mul _ (by fun_prop), resolvent_time_exp hlam, mul_zero, Real.exp_zero,
          ← ENNReal.ofReal_mul (show 0 ≤ 2 * D by positivity)]
        congr 1
        ring
  have hlate : (∫⁻ s in Ioo (t / 2) t, f s) ≤ ENNReal.ofReal (4 * D / lam) := by
    calc
      _ ≤ ∫⁻ s in Ioo (t / 2) t, ENNReal.ofReal
          ((Real.exp (-lam * (t / 2)) * D) * Real.sqrt (t / (t - s))) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs₀ : 0 < s := by linarith [hs.1]
        apply ENNReal.ofReal_le_ofReal
        have he : Real.exp (-lam * s) ≤ Real.exp (-lam * (t / 2)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.1.le (neg_nonpos.mpr hlam.le))
        calc
          _ ≤ Real.exp (-lam * s) * D * Real.sqrt (t / (t - s)) := by
            gcongr
            exact hb s ⟨hs₀, hs.2⟩
          _ ≤ _ := by gcongr
      _ ≤ ∫⁻ s in Ioo 0 t, ENNReal.ofReal
          ((Real.exp (-lam * (t / 2)) * D) * Real.sqrt (t / (t - s))) :=
        lintegral_mono' (Measure.restrict_mono (Ioo_subset_Ioo_left (by positivity)) le_rfl) le_rfl
      _ ≤ _ := by
        have hn : 0 ≤ Real.exp (-lam * (t / 2)) * D := by positivity
        simp_rw [ENNReal.ofReal_mul hn]
        rw [lintegral_const_mul _ (by fun_prop), resolvent_time_weight ht, ← ENNReal.ofReal_mul hn]
        apply ENNReal.ofReal_le_ofReal
        have hp : lam * (t / 2) ≤ Real.exp (lam * (t / 2)) := by
          linarith [Real.add_one_le_exp (lam * (t / 2))]
        have ht' : lam * (t / 2) * Real.exp (-lam * (t / 2)) ≤ 1 := by
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
          exact hp
        apply (le_div_iff₀ hlam).2
        calc
          _ = (lam * (t / 2) * Real.exp (-lam * (t / 2))) * (4 * D) := by ring
          _ ≤ 4 * D := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht' (by positivity)
  calc
    _ ≤ ENNReal.ofReal (2 * D / lam) + ENNReal.ofReal (4 * D / lam) := add_le_add hearly hlate
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private theorem resolvent_time_Ioo_half_pow :
    (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(1 / 2) : ℝ))) = 2 := by
  have hr : -1 < (-(1 / 2) : ℝ) := by norm_num
  have hi : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Real.rpow_nonneg hs.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Ioo_subset_Ioc_self) hn,
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hr)]
  norm_num [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow]

private theorem resolvent_time_exp_half_pow {lam : ℝ} (hlam : 1 ≤ lam) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
      (Real.exp (-lam * s) * s ^ (-(1 / 2) : ℝ))) ≤ 3 := by
  rw [resolvent_time_split_Ioi zero_le_one]
  have h₁ : (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal
      (Real.exp (-lam * s) * s ^ (-(1 / 2) : ℝ))) ≤ 2 := by
    rw [← resolvent_time_Ioo_half_pow]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply ENNReal.ofReal_le_ofReal
    have he : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hs.1.le _)
  have h₂ : (∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal
      (Real.exp (-lam * s) * s ^ (-(1 / 2) : ℝ))) ≤ 1 := by
    calc
      _ ≤ ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-lam * s)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hp : s ^ (-(1 / 2) : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hs.le (by norm_num)
        apply ENNReal.ofReal_le_ofReal
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
      _ ≤ 1 := by
        rw [resolvent_time_exp (by linarith : 0 < lam), mul_one, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        apply (div_le_iff₀ (by linarith : 0 < lam)).2
        rw [one_mul]
        exact (Real.exp_le_one_iff.mpr (by linarith)).trans hlam
  calc
    _ ≤ 2 + 1 := add_le_add h₁ h₂
    _ = _ := by norm_num

public theorem resolvent_time_le_log {b : ℝ → ℝ} {D E k d lam : ℝ}
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hk : 0 ≤ k) (hd : 0 < d) (hlam : 1 ≤ lam)
    (hb₁ : ∀ s > 0, b s ≤ D / d ^ 2)
    (hb₂ : ∀ s > 0, b s ≤ k * s⁻¹ + E * s ^ (-(1 / 2) : ℝ) + E) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-lam * s) * b s)) ≤
      ENNReal.ofReal (k * Real.log (lam⁻¹ / min (d ^ 2) lam⁻¹) + D + k + 4 * E) := by
  have hl : 0 < lam := by linarith
  let a := min (d ^ 2) lam⁻¹
  let c := lam⁻¹
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-lam * s) * b s)
  let r : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal
    (E * (Real.exp (-lam * s) * s ^ (-(1 / 2) : ℝ)) + E * Real.exp (-lam * s))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hac : a ≤ c := min_le_right _ _
  have hr : Measurable r := by dsimp [r]; fun_prop
  have hrint : (∫⁻ s in Ioi 0, r s) ≤ ENNReal.ofReal (4 * E) := by
    have hm' : (∫⁻ s in Ioi 0, r s) = ∫⁻ s in Ioi 0,
        ENNReal.ofReal E * ENNReal.ofReal (Real.exp (-lam * s) * s ^ (-(1 / 2) : ℝ)) +
        ENNReal.ofReal E * ENNReal.ofReal (Real.exp (-lam * s)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hn : 0 ≤ E * (Real.exp (-lam * s) * s ^ (-(1 / 2) : ℝ)) :=
        mul_nonneg hE (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.le _))
      have hn' : 0 ≤ E * Real.exp (-lam * s) := by positivity
      change ENNReal.ofReal (E * (Real.exp (-lam * s) * s ^ (-(1 / 2) : ℝ)) +
        E * Real.exp (-lam * s)) = _
      rw [ENNReal.ofReal_add hn hn', ENNReal.ofReal_mul hE,
        ENNReal.ofReal_mul hE]
    have hm : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-lam * s))) := by fun_prop
    have hmp : Measurable (fun s : ℝ =>
        ENNReal.ofReal (Real.exp (-lam * s) * s ^ (-(1 / 2) : ℝ))) := by fun_prop
    rw [hm', lintegral_add_right _ (hm.const_mul _), lintegral_const_mul _ hmp,
      lintegral_const_mul _ hm, resolvent_time_exp hl, mul_zero, Real.exp_zero]
    have hc : ENNReal.ofReal (1 / lam) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hl).2 (by simpa only [one_mul] using hlam))
    calc
      _ ≤ ENNReal.ofReal E * 3 + ENNReal.ofReal E * 1 := by
        gcongr
        exact resolvent_time_exp_half_pow hlam
      _ = _ := by
        rw [← mul_add, show (3 : ℝ≥0∞) + 1 = 4 by norm_num, mul_comm, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num)]
  have hearly : (∫⁻ s in Ioo 0 a, f s) ≤ ENNReal.ofReal D := by
    calc
      _ ≤ ∫⁻ _ in Ioo 0 a, ENNReal.ofReal (D / d ^ 2) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        apply ENNReal.ofReal_le_ofReal
        have he : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        calc
          _ ≤ Real.exp (-lam * s) * (D / d ^ 2) := by gcongr; exact hb₁ s hs.1
          _ ≤ _ := by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right he (show 0 ≤ D / d ^ 2 by positivity)
      _ ≤ _ := by
        rw [resolvent_time_Ioo_const (by positivity), sub_zero]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (D / d ^ 2) * d ^ 2 := by gcongr; exact min_le_left _ _
          _ = D := by field_simp
  have hmid : (∫⁻ s in Ioo a c, f s) ≤ ENNReal.ofReal (k * Real.log (c / a)) +
      ∫⁻ s in Ioo a c, r s := by
    calc
      _ ≤ ∫⁻ s in Ioo a c, ENNReal.ofReal (k * s⁻¹) + r s := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs₀ := ha.trans hs.1
        have he : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        rw [← ENNReal.ofReal_add (show 0 ≤ k * s⁻¹ by positivity)
          (show 0 ≤ _ + _ from add_nonneg
            (mul_nonneg hE (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs₀.le _)))
            (mul_nonneg hE (Real.exp_pos _).le))]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ Real.exp (-lam * s) * (k * s⁻¹ + E * s ^ (-(1 / 2) : ℝ) + E) := by
            gcongr
            exact hb₂ s hs₀
          _ ≤ _ := by
            dsimp only [r] at *
            rw [mul_add, mul_add]
            have h₁ : Real.exp (-lam * s) * (k * s⁻¹) ≤ k * s⁻¹ := by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ k * s⁻¹)
            linarith only [h₁, show Real.exp (-lam * s) * (E * s ^ (-(1 / 2) : ℝ)) =
              E * (Real.exp (-lam * s) * s ^ (-(1 / 2) : ℝ)) by ring,
              mul_comm (Real.exp (-lam * s)) E]
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul hk]
        rw [lintegral_add_right _ hr, lintegral_const_mul _ (by fun_prop),
          resolvent_time_Ioo_inv ha hac, ← ENNReal.ofReal_mul hk]
  have hlate : (∫⁻ s in Ioi c, f s) ≤ ENNReal.ofReal k + ∫⁻ s in Ioi c, r s := by
    calc
      _ ≤ ∫⁻ s in Ioi c, ENNReal.ofReal (k * lam * Real.exp (-lam * s)) + r s := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hc₀ : 0 < c := by positivity
        have hs₀ := hc₀.trans hs
        have hs' : s⁻¹ ≤ lam := by
          simpa only [c, inv_inv] using inv_anti₀ hc₀ hs.le
        rw [← ENNReal.ofReal_add (show 0 ≤ k * lam * Real.exp (-lam * s) by positivity)
          (show 0 ≤ _ + _ from add_nonneg
            (mul_nonneg hE (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs₀.le _)))
            (mul_nonneg hE (Real.exp_pos _).le))]
        apply ENNReal.ofReal_le_ofReal
        have h₁ : k * s⁻¹ ≤ k * lam := by gcongr
        calc
          _ ≤ Real.exp (-lam * s) * (k * s⁻¹ + E * s ^ (-(1 / 2) : ℝ) + E) := by
            gcongr
            exact hb₂ s hs₀
          _ ≤ Real.exp (-lam * s) * (k * lam + E * s ^ (-(1 / 2) : ℝ) + E) := by gcongr
          _ = _ := by ring
      _ ≤ _ := by
        have hkl : 0 ≤ k * lam := by positivity
        simp_rw [ENNReal.ofReal_mul hkl]
        rw [lintegral_add_right _ hr, lintegral_const_mul _ (by fun_prop),
          resolvent_time_exp hl, ← ENNReal.ofReal_mul hkl]
        gcongr
        have he : Real.exp (-lam * c) ≤ 1 := Real.exp_le_one_iff.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (inv_nonneg.mpr hl.le)))
        calc
          _ ≤ k * lam * (1 / lam) := by gcongr
          _ = k := by field_simp
  change (∫⁻ s in Ioi 0, f s) ≤ _
  rw [resolvent_time_split_Ioi ha.le, resolvent_time_split_Ioi hac]
  calc
    _ ≤ ENNReal.ofReal D + ((ENNReal.ofReal (k * Real.log (c / a)) +
        ∫⁻ s in Ioo a c, r s) + (ENNReal.ofReal k + ∫⁻ s in Ioi c, r s)) :=
      add_le_add hearly (add_le_add hmid hlate)
    _ = ENNReal.ofReal (k * Real.log (c / a)) + ENNReal.ofReal D + ENNReal.ofReal k +
        (∫⁻ s in Ioi a, r s) := by rw [resolvent_time_split_Ioi hac]; ac_rfl
    _ ≤ ENNReal.ofReal (k * Real.log (c / a)) + ENNReal.ofReal D + ENNReal.ofReal k +
        ENNReal.ofReal (4 * E) := by
      gcongr
      exact (lintegral_mono' (Measure.restrict_mono (Ioi_subset_Ioi ha.le) le_rfl) le_rfl).trans hrint
    _ = _ := by
      have hlog : 0 ≤ Real.log (c / a) := Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using hac))
      rw [← ENNReal.ofReal_add (mul_nonneg hk hlog) hD,
        ← ENNReal.ofReal_add (by positivity) hk, ← ENNReal.ofReal_add (by positivity) (by positivity)]

public theorem resolvent_time_weighted_le {b : ℝ → ℝ} {M lam t : ℝ}
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (ht : 0 < t)
    (hb₀ : ∀ s ∈ Ioo 0 t, 0 ≤ b s)
    (hb₁ : ∀ s ∈ Ioo 0 t, b s ≤ M * s⁻¹) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal
      (Real.exp (-lam * s) * b s * Real.sqrt (t / (t - s)))) ≤
      (∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-lam * s) * b s)) + ENNReal.ofReal (5 * M) := by
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal
    (Real.exp (-lam * s) * b s * Real.sqrt (t / (t - s)))
  let u : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-lam * s) * b s)
  change (∫⁻ s in Ioo 0 t, f s) ≤ _
  rw [resolvent_time_split (show 0 ≤ t / 2 by positivity) (show t / 2 ≤ t by linarith)]
  have hearly : (∫⁻ s in Ioo 0 (t / 2), f s) ≤ (∫⁻ s in Ioi 0, u s) + ENNReal.ofReal M := by
    calc
      _ ≤ ∫⁻ s in Ioo 0 (t / 2), u s + ENNReal.ofReal (2 * M / t) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hst : s ∈ Ioo 0 t := ⟨hs.1, by linarith [hs.2]⟩
        have he : Real.exp (-lam * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hs.1.le)
        change f s ≤ ENNReal.ofReal (Real.exp (-lam * s) * b s) + ENNReal.ofReal (2 * M / t)
        rw [← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (hb₀ s hst)) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ Real.exp (-lam * s) * b s * (1 + 2 * s / t) := by
            exact mul_le_mul_of_nonneg_left (resolvent_time_weight_le hs.1.le hs.2.le ht)
              (mul_nonneg (Real.exp_pos _).le (hb₀ s hst))
          _ = Real.exp (-lam * s) * b s + Real.exp (-lam * s) * b s * (2 * s / t) := by ring
          _ ≤ Real.exp (-lam * s) * b s + 1 * (M * s⁻¹) * (2 * s / t) := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (mul_le_mul he (hb₁ s hst) (hb₀ s hst) zero_le_one)
              (show 0 ≤ 2 * s / t from div_nonneg (mul_nonneg (by norm_num) hs.1.le) ht.le))
          _ = _ := by field_simp [hs.1.ne']
      _ ≤ _ := by
        rw [lintegral_add_right _ measurable_const, resolvent_time_Ioo_const (by positivity), sub_zero,
          show 2 * M / t * (t / 2) = M by field_simp]
        gcongr
        exact Ioo_subset_Ioi_self
  have hlate : (∫⁻ s in Ioo (t / 2) t, f s) ≤ ENNReal.ofReal (4 * M) := by
    calc
      _ ≤ ∫⁻ s in Ioo (t / 2) t, ENNReal.ofReal ((2 * M / t) * Real.sqrt (t / (t - s))) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs₀ : 0 < s := by linarith [hs.1]
        have hst : s ∈ Ioo 0 t := ⟨hs₀, hs.2⟩
        have he : Real.exp (-lam * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hs₀.le)
        have hi : s⁻¹ ≤ 2 / t := by
          simpa only [inv_div, one_div] using inv_anti₀ (show 0 < t / 2 by positivity) hs.1.le
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ 1 * (M * s⁻¹) * Real.sqrt (t / (t - s)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul he (hb₁ s hst) (hb₀ s hst) zero_le_one) (Real.sqrt_nonneg _)
          _ ≤ _ := by
            rw [one_mul, show 2 * M / t = M * (2 / t) by ring]
            gcongr
      _ ≤ ∫⁻ s in Ioo 0 t, ENNReal.ofReal ((2 * M / t) * Real.sqrt (t / (t - s))) :=
        lintegral_mono' (Measure.restrict_mono (Ioo_subset_Ioo_left (by positivity)) le_rfl) le_rfl
      _ = _ := by
        have hn : 0 ≤ 2 * M / t := by positivity
        simp_rw [ENNReal.ofReal_mul hn]
        rw [lintegral_const_mul _ (by fun_prop), resolvent_time_weight ht, ← ENNReal.ofReal_mul hn]
        congr 1
        field_simp
        ring
  calc
    _ ≤ ((∫⁻ s in Ioi 0, u s) + ENNReal.ofReal M) + ENNReal.ofReal (4 * M) :=
      add_le_add hearly hlate
    _ = _ := by
      rw [add_assoc, ← ENNReal.ofReal_add hM (by positivity), show M + 4 * M = 5 * M by ring]

end KPZ
