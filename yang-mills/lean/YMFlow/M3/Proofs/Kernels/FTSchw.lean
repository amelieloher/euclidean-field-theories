module

public import YMFlow.M3.Proofs.Kernels.FTGauss

/-!
# l.kernels, helper: the Fourier transform of `e^{-|k|²}|k|^{-2}` on `ℝ⁴`

By Schwinger's formula `e^{-a}a⁻¹ = ∫_1^∞ e^{-sa} ds`, Fubini and the Gaussian transform,
`∫ e^{-|k|²}|k|^{-2}e^{ik·x} dk = 4π²(1 - e^{-|x|²/4})/|x|²` for `x ≠ 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex Filter Topology

namespace YMFlow.M3.Proofs.Kernels

lemma continuous_esq : Continuous esq := by unfold esq; fun_prop

lemma integrable_schw1 (x : Dir → ℝ) :
    Integrable (fun p : (Dir → ℝ) × ℝ => ((Real.exp (-(p.2 * esq p.1)) : ℝ) : ℂ) * ek x p.1)
      (volume.prod (volume.restrict (Ioi 1))) := by
  have hm : AEStronglyMeasurable
      (fun p : (Dir → ℝ) × ℝ => ((Real.exp (-(p.2 * esq p.1)) : ℝ) : ℂ) * ek x p.1)
      (volume.prod (volume.restrict (Ioi 1))) := by
    apply Continuous.aestronglyMeasurable
    have := continuous_esq; have := continuous_ek x
    fun_prop
  refine (integrable_prod_iff' hm).2 ⟨?_, ?_⟩
  · exact (ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun s hs => integrable_gauss (lt_trans one_pos hs) x)
  · have h : IntegrableOn (fun s : ℝ => π ^ 2 * s ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
    refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hs0 : 0 < s := lt_trans one_pos (show (1 : ℝ) < s from hs)
    simp only [norm_mul, norm_ek, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    rw [integral_rgauss hs0, Real.rpow_neg hs0.le, div_pow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp

/-- The `s`-integral of the Schwinger representation of `e^{-|k|²}|k|^{-2}`. -/
lemma schw1_s_integral {c : ℝ} (hc : 0 < c) :
    ∫ s in Ioi (1 : ℝ), (π / s) ^ 2 * Real.exp (-(c / (4 * s))) =
      4 * π ^ 2 / c - 4 * π ^ 2 * Real.exp (-(c / 4)) / c := by
  have e : ∀ s : ℝ, -(c / (4 * s)) = -(c / 4) * s⁻¹ := fun s => by ring
  simp_rw [e]
  set F : ℝ → ℝ := fun s => 4 * π ^ 2 * Real.exp (-(c / 4) * s⁻¹) / c
  have hd : ∀ s ∈ Ici (1 : ℝ), HasDerivAt F ((π / s) ^ 2 * Real.exp (-(c / 4) * s⁻¹)) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
    have h1 := (((hasDerivAt_inv hs0.ne').const_mul (-(c / 4))).exp.const_mul (4 * π ^ 2)).div_const c
    refine h1.congr_deriv ?_
    field_simp
  have ht : Tendsto F atTop (𝓝 (4 * π ^ 2 / c)) := by
    have h0 : Tendsto (fun s : ℝ => -(c / 4) * s⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (-(c / 4))
    have h2 := ((Real.continuous_exp.tendsto _).comp h0).const_mul (4 * π ^ 2)
    simp only [Function.comp_def, Real.exp_zero, mul_one] at h2
    exact h2.div_const c
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_Ioi_deriv_of_nonneg' hd (fun s _ => by positivity) ht) ht]
  simp only [F, inv_one, mul_one]

/-- **`∫ e^{-|k|²}|k|^{-2}e^{ik·x} dk = 4π²(1 - e^{-|x|²/4})/|x|²`.** -/
theorem schw1_ft {x : Dir → ℝ} (hx : x ≠ 0) :
    ∫ k, ((Real.exp (-esq k) * (esq k)⁻¹ : ℝ) : ℂ) * ek x k =
      ((4 * π ^ 2 * (1 - Real.exp (-(esq x / 4))) / esq x : ℝ) : ℂ) := by
  have hk : (fun k => ((Real.exp (-esq k) * (esq k)⁻¹ : ℝ) : ℂ) * ek x k) =ᵐ[volume]
      fun k => ∫ s in Ioi (1 : ℝ), ((Real.exp (-(s * esq k)) : ℝ) : ℂ) * ek x k := by
    filter_upwards [Measure.ae_ne volume (0 : Dir → ℝ)] with k hk
    rw [integral_mul_const, integral_complex_ofReal, schwinger1 (Lib.Misc.esq_pos hk)]
  rw [integral_congr_ae hk, integral_integral_swap (integrable_schw1 x)]
  have hs : ∀ s ∈ Ioi (1 : ℝ), ∫ k, ((Real.exp (-(s * esq k)) : ℝ) : ℂ) * ek x k =
      (((π / s) ^ 2 * Real.exp (-(esq x / (4 * s))) : ℝ) : ℂ) :=
    fun s hs => gauss_ft (lt_trans one_pos hs) x
  rw [setIntegral_congr_fun measurableSet_Ioi hs, integral_complex_ofReal,
    schw1_s_integral (Lib.Misc.esq_pos hx)]
  congr 1
  ring

end YMFlow.M3.Proofs.Kernels
