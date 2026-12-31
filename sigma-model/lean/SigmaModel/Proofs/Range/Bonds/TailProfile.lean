module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Tail primitives for the limiting bond response, P2:L6438–6456. -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SigmaModel.RangeBonds

theorem tail_nonneg_le {k : ℝ → ℝ} (hi : IntegrableOn k (Ioi 0))
    (hk : ∀ t > 0, 0 ≤ k t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (∫ s in Ioi t, k s) ∧ (∫ s in Ioi t, k s) ≤ ∫ s in Ioi 0, k s := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun s hs => hk s (ht.trans_lt hs)), ?_⟩
  exact setIntegral_mono_set hi
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hk))
    (ae_of_all _ fun s hs => ht.trans_lt hs)

theorem tail_pos {k : ℝ → ℝ} (hi : IntegrableOn k (Ioi 0))
    (hk : ∀ t > 0, 0 < k t) {t : ℝ} (ht : 0 ≤ t) :
    0 < ∫ s in Ioi t, k s := by
  have hpos : ∀ s ∈ Ioi t, 0 < k s := fun s hs => hk s (ht.trans_lt hs)
  have hsub : Ioi t ⊆ Ioi 0 := fun s hs => ht.trans_lt hs
  apply (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => (hpos s hs).le))
    (hi.mono_set hsub)).2
  have hle : volume (Ioi t) ≤ (volume.restrict (Ioi t)) (Function.support k) := by
    rw [← Measure.restrict_apply_self]
    exact measure_mono (fun s hs => (hpos s hs).ne')
  exact lt_of_lt_of_le (by simp) hle

theorem tail_continuous_deriv {k : ℝ → ℝ}
    (hc : ContinuousOn k (Ici 0)) (hi : IntegrableOn k (Ioi 0)) :
    ContinuousOn (fun t => ∫ s in Ioi t, k s) (Ici 0) ∧
    (∀ t > 0, HasDerivAt (fun t => ∫ s in Ioi t, k s) (-k t) t) ∧
    Tendsto (fun t => ∫ s in Ioi t, k s) atTop (𝓝 0) := by
  let p : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, k s
  have heq (t : ℝ) (ht : 0 ≤ t) :
      (∫ s in Ioi t, k s) = (∫ s in Ioi 0, k s) - p t := by
    unfold p
    linarith [intervalIntegral.integral_Ioi_sub_Ioi hi ht]
  have hp : ∀ t > 0, HasDerivAt p (k t) t := by
    intro t ht
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2
        (hi.mono_set Ioc_subset_Ioi_self)
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
        (hc.mono Ioi_subset_Ici_self) t ht
    · exact hc.continuousAt (Ici_mem_nhds ht)
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousOn.congr _ (fun t ht => heq t ht)
    apply continuousOn_const.sub
    intro t ht
    have hT : 0 < t + 1 := by linarith [mem_Ici.mp ht]
    have hpc : ContinuousOn p (uIcc 0 (t + 1)) :=
      intervalIntegral.continuousOn_primitive_interval
        (hc.mono (by rw [uIcc_of_le hT.le]; exact Icc_subset_Ici_self)).integrableOn_uIcc
    have hmem : t ∈ uIcc 0 (t + 1) := by
      rw [uIcc_of_le hT.le]
      exact ⟨ht, by linarith⟩
    exact (hpc t hmem).mono_of_mem_nhdsWithin
      (by
        rw [uIcc_of_le hT.le]
        exact inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith))))
  · intro t ht
    have hd : HasDerivAt (fun y => (∫ s in Ioi 0, k s) - p y) (-k t) t := by
      exact (hp t ht).const_sub (∫ s in Ioi 0, k s)
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact heq y hy.le
  · have h := (tendsto_const_nhds.sub
      (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id) :
      Tendsto (fun t => (∫ s in Ioi 0, k s) - p t) atTop
        (𝓝 ((∫ s in Ioi 0, k s) - ∫ s in Ioi 0, k s)))
    rw [sub_self] at h
    exact h.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
                       exact (heq t ht).symm)

theorem exp_weight_le_one {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    Real.exp (-u * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hu ht])

theorem weighted_tail_integrable {k : ℝ → ℝ} (hc : ContinuousOn k (Ici 0))
    (hi : IntegrableOn k (Ioi 0)) (hk : ∀ t > 0, 0 ≤ k t)
    {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun t => Real.exp (-u * t) * k t * (∫ s in Ioi t, k s)) (Ioi 0) := by
  have hc' := (tail_continuous_deriv hc hi).1
  have hcont : ContinuousOn (fun t => Real.exp (-u * t) * k t *
      (∫ s in Ioi t, k s)) (Ioi 0) :=
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-u * t))).continuousOn.mul
      (hc.mono Ioi_subset_Ici_self)).mul (hc'.mono Ioi_subset_Ici_self)
  apply (hi.const_mul (∫ s in Ioi 0, k s)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
  obtain ⟨h0, hle⟩ := tail_nonneg_le hi hk ht.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hk t ht)) h0)]
  calc
    _ ≤ 1 * k t * (∫ s in Ioi t, k s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (exp_weight_le_one hu ht.le) (hk t ht)) h0
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hle (hk t ht)

theorem weighted_tail_positive {k : ℝ → ℝ} (hc : ContinuousOn k (Ici 0))
    (hi : IntegrableOn k (Ioi 0)) (hk : ∀ t > 0, 0 < k t) :
    0 < ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * k t * (∫ s in Ioi t, k s) := by
  have hpos : ∀ t ∈ Ioi (0 : ℝ),
      0 < Real.exp (-1 * t) * k t * (∫ s in Ioi t, k s) :=
    fun t ht => mul_pos (mul_pos (Real.exp_pos _) (hk t ht)) (tail_pos hi hk ht.le)
  apply (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => (hpos t ht).le))
    (weighted_tail_integrable hc hi (fun t ht => (hk t ht).le) zero_le_one)).2
  have hle : volume (Ioi (0 : ℝ)) ≤
      (volume.restrict (Ioi 0)) (Function.support
        (fun t => Real.exp (-1 * t) * k t * (∫ s in Ioi t, k s))) := by
    rw [← Measure.restrict_apply_self]
    exact measure_mono (fun t ht => (hpos t ht).ne')
  exact lt_of_lt_of_le (by simp) hle

theorem weighted_integrable_of_bounded {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    {M u : ℝ} (hb : ∀ t ≥ 0, |f t| ≤ M) (hu : 0 < u) :
    IntegrableOn (fun t => Real.exp (-u * t) * f t) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hu) 0).const_mul M).mono'
  · exact (((by fun_prop : Continuous (fun t : ℝ => Real.exp (-u * t))).continuousOn.mul
      (hc.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb t ht.le) (Real.exp_pos _).le

theorem tail_profile_laplace {k : ℝ → ℝ} (hc : ContinuousOn k (Ici 0))
    (hi : IntegrableOn k (Ioi 0)) (hk : ∀ t > 0, 0 ≤ k t)
    (d : ℝ) (hd : 0 ≤ d) (u : ℝ) (hu : 0 ≤ u) :
    let J := fun t => 2 * d * (∫ s in Ioi t, k s) ^ 2
    (J 0 - (if 0 < u then u * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * J t else 0)) =
      4 * d * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * k t * (∫ s in Ioi t, k s) := by
  dsimp only
  let H := fun t => ∫ s in Ioi t, k s
  let J := fun t => 2 * d * H t ^ 2
  have ⟨hcont, hder, hlim⟩ := tail_continuous_deriv hc hi
  have hJc : ContinuousOn J (Ici 0) := continuousOn_const.mul (hcont.pow 2)
  have hJd (t : ℝ) (ht : 0 < t) : HasDerivAt J (-4 * d * k t * H t) t := by
    convert ((hder t ht).pow 2).const_mul (2 * d) using 1
    ring
  have hJlim : Tendsto J atTop (𝓝 0) := by
    convert (hlim.pow 2).const_mul (2 * d) using 1
    ring
  have hJb (t : ℝ) (ht : 0 ≤ t) : |J t| ≤ 2 * d * H 0 ^ 2 := by
    obtain ⟨h0, hle⟩ := tail_nonneg_le hi hk ht
    rw [abs_of_nonneg (by dsimp [J]; positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 2) (by positivity)
  by_cases hu' : 0 < u
  · have heint := weighted_integrable_of_bounded hJc hJb hu'
    have hkint := weighted_tail_integrable hc hi hk hu
    have hprod : Tendsto (fun t => Real.exp (-u * t) * J t) atTop (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun t => |J t|)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (exp_weight_le_one hu ht)
      · simpa using hJlim.abs
    have hdc (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun t => Real.exp (-u * t) * J t)
          (-(u * (Real.exp (-u * t) * J t)) -
            4 * d * (Real.exp (-u * t) * k t * H t)) t := by
      have hE := ((hasDerivAt_id t).const_mul (-u)).exp
      convert hE.mul (hJd t ht) using 1
      · rfl
      · simp only [id_eq]
        ring
    have hEcont : Continuous (fun t : ℝ => Real.exp (-u * t)) := by fun_prop
    have ha := heint.const_mul (-u)
    have hb := hkint.const_mul (4 * d)
    have hdc' (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun t => Real.exp (-u * t) * J t)
          ((-u) * (Real.exp (-u * t) * J t) -
            4 * d * (Real.exp (-u * t) * k t * H t)) t := by
      simpa only [neg_mul] using hdc t ht
    have h := integral_Ioi_of_hasDerivAt_of_tendsto
      (hEcont.continuousOn.mul hJc 0 (by simp)) hdc' (ha.sub hb) hprod
    rw [integral_sub ha hb, integral_const_mul, integral_const_mul] at h
    change J 0 - (if 0 < u then u * ∫ t in Ioi (0 : ℝ),
      Real.exp (-u * t) * J t else 0) =
      4 * d * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * k t * H t
    rw [ite_eq_left hu']
    change -u * (∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * J t) -
      4 * d * (∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * k t * H t) =
      0 - Real.exp (-u * 0) * J 0 at h
    simp only [mul_zero, Real.exp_zero, one_mul, zero_sub] at h
    linarith
  · have hu0 : u = 0 := le_antisymm (le_of_not_gt hu') hu
    subst u
    have hkint := weighted_tail_integrable hc hi hk (u := 0) le_rfl
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hkint
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (hJc 0 (by simp))
      (fun t ht => hJd t ht) (by
        apply (hkint.const_mul (-4 * d)).congr
        exact ae_of_all _ fun t => by dsimp [H]; ring) hJlim
    change J 0 - (if 0 < (0 : ℝ) then _ else 0) = _
    simp only [lt_self_iff_false, ite_false, sub_zero, neg_zero, zero_mul,
      Real.exp_zero, one_mul]
    have heq : (fun t => -4 * d * k t * H t) =
        fun t => -(4 * d * (k t * H t)) := by
      funext t
      ring
    rw [heq, integral_neg, integral_const_mul, zero_sub] at h
    change J 0 = 4 * d * ∫ t in Ioi (0 : ℝ), k t * H t
    linarith

theorem weighted_transform_stable {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {Mf Mg δ u : ℝ} (hfb : ∀ t ≥ 0, |f t| ≤ Mf) (hgb : ∀ t ≥ 0, |g t| ≤ Mg)
    (hδ : 0 ≤ δ) (hdiff : ∀ t ≥ 0, |f t - g t| ≤ δ) (hu : 0 ≤ u) :
    |(f 0 - (if 0 < u then u * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * f t else 0)) -
      (g 0 - (if 0 < u then u * ∫ t in Ioi (0 : ℝ),
        Real.exp (-u * t) * g t else 0))| ≤ 2 * δ := by
  by_cases hu' : 0 < u
  · rw [ite_eq_left hu', ite_eq_left hu']
    have hfi := weighted_integrable_of_bounded hf hfb hu'
    have hgi := weighted_integrable_of_bounded hg hgb hu'
    have hdi := hfi.sub hgi
    have hbound : |(∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * f t) -
        ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * g t| ≤ δ / u := by
      rw [← integral_sub hfi hgi, ← Real.norm_eq_abs]
      apply (norm_integral_le_integral_norm _).trans
      have hmi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hu') 0).const_mul δ
      refine (setIntegral_mono_on hdi.norm hmi measurableSet_Ioi ?_).trans_eq ?_
      · intro t ht
        change ‖Real.exp (-u * t) * f t - Real.exp (-u * t) * g t‖ ≤
          δ * Real.exp (-u * t)
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hdiff t ht.le) (Real.exp_pos _).le
      · rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hu')]
        simp [div_eq_mul_inv]
    rw [show f 0 - u * (∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * f t) -
      (g 0 - u * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * g t) =
      (f 0 - g 0) - u * ((∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * f t) -
        ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * g t) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg hu]
    have hmul := mul_le_mul_of_nonneg_left hbound hu
    rw [mul_div_cancel₀ δ hu'.ne'] at hmul
    linarith [hdiff 0 le_rfl]
  · simp only [ite_eq_right hu', sub_zero]
    linarith [hdiff 0 le_rfl]

/-- An interior derivative bound controls the variation at the closed endpoints. -/
theorem abs_sub_le_of_hasDerivAt_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt f v t ∧ |v| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨t, ht, heq⟩ := exists_deriv_eq_slope f hab hc
    (fun t ht => ((hd t ht).choose_spec.1).differentiableAt.differentiableWithinAt)
  obtain ⟨v, hv, hbound⟩ := hd t ht
  rw [hv.deriv] at heq
  have heq' : f b - f a = v * (b - a) := by
    field_simp at heq
    linarith
  rw [heq', abs_mul, abs_of_nonneg (sub_nonneg.mpr hab.le)]
  exact mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr hab.le)

end SigmaModel.RangeBonds
