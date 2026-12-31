module

public import YMFlow.M3.Proofs.Kernels.FTSchw

/-!
# l.kernels, helper: Schwinger and Fubini for `e^{-|k|²}|k|^{-4}(e^{ik·x} - 1)` on `ℝ⁴`

`e^{-a}a^{-2} = ∫_1^∞ (s-1)e^{-sa} ds`, and
`∫ e^{-|k|²}|k|^{-4}(e^{ik·x} - 1) dk = ∫_1^∞ (s-1)(π/s)²(e^{-|x|²/(4s)} - 1) ds`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex Filter Topology

namespace YMFlow.M3.Proofs.Kernels

/-- **Schwinger** (order two): `e^{-a}a^{-2} = ∫_1^∞ (s-1)e^{-sa} ds`. -/
lemma schwinger2 {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi (1 : ℝ), (s - 1) * Real.exp (-(s * a)) = Real.exp (-a) * (a ^ 2)⁻¹ := by
  set F : ℝ → ℝ := fun s => -(Real.exp (-(s * a)) * ((s - 1) / a + (a ^ 2)⁻¹))
  have hd : ∀ s ∈ Ici (1 : ℝ), HasDerivAt F ((s - 1) * Real.exp (-(s * a))) s := by
    intro s _
    have h1 := ((((hasDerivAt_id s).mul_const a).neg.exp).mul
      ((((hasDerivAt_id s).sub_const 1).div_const a).add_const (a ^ 2)⁻¹)).neg
    refine h1.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    field_simp
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => s * a) atTop atTop := tendsto_id.atTop_mul_const ha
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero).comp h1
    have h4 := ((h2.div_const (a ^ 2)).sub (h3.mul_const (1 / a - (a ^ 2)⁻¹))).neg
    simp only [zero_div, zero_mul, sub_zero, neg_zero] at h4
    refine h4.congr fun s => ?_
    simp only [Function.comp_def, pow_one, F]
    field_simp
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_Ioi_deriv_of_nonneg' hd (fun s hs => mul_nonneg (by simp only [mem_Ioi] at hs; linarith)
      (Real.exp_pos _).le) ht) ht]
  simp only [F, one_mul, sub_self, zero_div, zero_add]
  ring

lemma norm_ek_sub_one_le (x k : Dir → ℝ) : ‖ek x k - 1‖ ≤ 4 * ‖k‖ * ‖x‖ := by
  rw [ek]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, M3.Extension.kdot]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i ∈ (Finset.univ : Finset Dir), |k i * x i| ≤ ‖k‖ * ‖x‖ := fun i _ => by
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm k i) (norm_le_pi_norm x i) (abs_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma norm_mul_gauss_le {s : ℝ} (hs : 0 < s) (k : Dir → ℝ) :
    ‖k‖ * Real.exp (-(s * esq k)) * Real.sqrt s ≤ Real.exp (-(s / 2 * esq k)) := by
  set t := s * esq k
  have ht : 0 ≤ t := mul_nonneg hs.le (Lib.Misc.esq_nonneg k)
  have h1 : Real.sqrt s * ‖k‖ ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (norm_nonneg k), ← Real.sqrt_mul hs.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Lib.Resolvent.sq_norm_le_esq k) hs.le)
  have h2 : Real.sqrt t ≤ Real.exp (t / 2) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
    · push_cast
      rw [show (2 : ℝ) * (t / 2) = t by ring]
      linarith [Real.add_one_le_exp t]
  have h3 : -(s / 2 * esq k) = t / 2 + -t := by simp only [t]; ring
  rw [h3, Real.exp_add]
  calc ‖k‖ * Real.exp (-t) * Real.sqrt s = (Real.sqrt s * ‖k‖) * Real.exp (-t) := by ring
    _ ≤ Real.exp (t / 2) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le

lemma norm_schw2_integrand_le {s : ℝ} (hs : 1 < s) (x k : Dir → ℝ) :
    ‖((((s - 1) * Real.exp (-(s * esq k)) : ℝ)) : ℂ) * (ek x k - 1)‖ ≤
      4 * ‖x‖ * Real.sqrt s * Real.exp (-(s / 2 * esq k)) := by
  have hs0 : 0 < s := lt_trans one_pos hs
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
  have h1 := norm_mul_gauss_le hs0 k
  have h2 : s - 1 ≤ Real.sqrt s * Real.sqrt s := by rw [Real.mul_self_sqrt hs0.le]; linarith
  calc (s - 1) * Real.exp (-(s * esq k)) * ‖ek x k - 1‖
      ≤ (s - 1) * Real.exp (-(s * esq k)) * (4 * ‖k‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_ek_sub_one_le x k)
          (mul_nonneg (by linarith) (Real.exp_pos _).le)
    _ = 4 * ‖x‖ * (s - 1) * (‖k‖ * Real.exp (-(s * esq k))) := by ring
    _ ≤ 4 * ‖x‖ * (Real.sqrt s * Real.sqrt s) * (‖k‖ * Real.exp (-(s * esq k))) := by
        gcongr
    _ = 4 * ‖x‖ * Real.sqrt s * (‖k‖ * Real.exp (-(s * esq k)) * Real.sqrt s) := by ring
    _ ≤ 4 * ‖x‖ * Real.sqrt s * Real.exp (-(s / 2 * esq k)) := by gcongr

lemma integrable_schw2 (x : Dir → ℝ) :
    Integrable (fun p : (Dir → ℝ) × ℝ =>
        ((((p.2 - 1) * Real.exp (-(p.2 * esq p.1)) : ℝ)) : ℂ) * (ek x p.1 - 1))
      (volume.prod (volume.restrict (Ioi 1))) := by
  have hm : AEStronglyMeasurable (fun p : (Dir → ℝ) × ℝ =>
        ((((p.2 - 1) * Real.exp (-(p.2 * esq p.1)) : ℝ)) : ℂ) * (ek x p.1 - 1))
      (volume.prod (volume.restrict (Ioi 1))) := by
    apply Continuous.aestronglyMeasurable
    have := continuous_esq; have := continuous_ek x
    fun_prop
  refine (integrable_prod_iff' hm).2 ⟨?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_)
    have hs0 : 0 < s := lt_trans one_pos (show (1 : ℝ) < s from hs)
    have h2 : Integrable (fun k : Dir → ℝ => ((Real.exp (-(s * esq k)) : ℝ) : ℂ)) :=
      (integrable_rgauss hs0).ofReal
    have h := ((integrable_gauss hs0 x).sub h2).const_mul ((s - 1 : ℝ) : ℂ)
    refine h.congr (ae_of_all _ fun k => ?_)
    simp only [Pi.sub_apply]
    push_cast
    ring
  · have hg : IntegrableOn (fun s : ℝ => 16 * π ^ 2 * ‖x‖ * s ^ (-(3 / 2) : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
    refine hg.mono' hm.norm.prod_swap.integral_prod_right' ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_)
    have hs1 : (1 : ℝ) < s := hs
    have hs0 : 0 < s := lt_trans one_pos hs1
    have hs2 : 0 < s / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hi : Integrable fun k : Dir → ℝ => 4 * ‖x‖ * Real.sqrt s * Real.exp (-(s / 2 * esq k)) :=
      (integrable_rgauss hs2).const_mul _
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi
      (ae_of_all _ fun k => norm_schw2_integrand_le hs1 x k)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_rgauss hs2, Real.sqrt_eq_rpow,
      show (-(3 / 2) : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub hs0, Real.rpow_two]
    field_simp
    ring

/-- **Fubini**: `∫ e^{-|k|²}|k|^{-4}(e^{ik·x} - 1) dk = ∫_1^∞ (s-1)(π/s)²(e^{-|x|²/(4s)} - 1) ds`. -/
theorem schw2_fubini (x : Dir → ℝ) :
    ∫ k, ((Real.exp (-esq k) * ((esq k) ^ 2)⁻¹ : ℝ) : ℂ) * (ek x k - 1) =
      ((∫ s in Ioi (1 : ℝ), (s - 1) * ((π / s) ^ 2 * (Real.exp (-(esq x / (4 * s))) - 1)) : ℝ) : ℂ) := by
  have hk : (fun k => ((Real.exp (-esq k) * ((esq k) ^ 2)⁻¹ : ℝ) : ℂ) * (ek x k - 1)) =ᵐ[volume]
      fun k => ∫ s in Ioi (1 : ℝ), ((((s - 1) * Real.exp (-(s * esq k)) : ℝ)) : ℂ) * (ek x k - 1) := by
    filter_upwards [Measure.ae_ne volume (0 : Dir → ℝ)] with k hk
    rw [integral_mul_const, integral_complex_ofReal, schwinger2 (Lib.Misc.esq_pos hk)]
  rw [integral_congr_ae hk, integral_integral_swap (integrable_schw2 x), ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := lt_trans one_pos (show (1 : ℝ) < s from hs)
  have e : ∀ k, ((((s - 1) * Real.exp (-(s * esq k)) : ℝ)) : ℂ) * (ek x k - 1) =
      ((s - 1 : ℝ) : ℂ) * (((Real.exp (-(s * esq k)) : ℝ) : ℂ) * ek x k -
        ((Real.exp (-(s * esq k)) : ℝ) : ℂ)) := fun k => by push_cast; ring
  simp_rw [e]
  have h2 : Integrable (fun k : Dir → ℝ => ((Real.exp (-(s * esq k)) : ℝ) : ℂ)) :=
    (integrable_rgauss hs0).ofReal
  rw [integral_const_mul, integral_sub (integrable_gauss hs0 x) h2,
    gauss_ft hs0, integral_complex_ofReal, integral_rgauss hs0]
  push_cast
  ring

end YMFlow.M3.Proofs.Kernels
