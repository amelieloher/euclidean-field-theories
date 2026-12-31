module

public import Phi44Eps.Statements.Foundations.FndB.GammaTwo
import Phi44Eps.Proofs.Foundations.GammaTwo.Kernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# `γ₂` as a double integral

Paper `paper/phi44eps.tex`, lines 8045–8092. The target is `gammaTwoDouble`: `gammaTwo_eq_kernel` for `Q = 1/(|q₁|^{3/2}|q₂|^{3/2}Σ²)`. The double integral is finite, because
`∫ t₂ dt₂ = 2t₁` on a slice and `2√t/(1+t^{3/2})²` is the derivative of the bounded increasing function `-(4/3)/(1+t^{3/2})`. So `γ₂ < ∞` needs no bound like (e.upper.single).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open GammaTwo

private noncomputable def pairKernel (p : ℝ × ℝ × ℝ) : ℝ≥0∞ := .ofReal (1 / (p.1 ^ (3 / 2 : ℝ) * p.2.1 ^ (3 / 2 : ℝ) * sig p ^ 2))

private theorem measurable_pairKernel : Measurable pairKernel := by
  have := measurable_sig
  unfold pairKernel
  fun_prop

private theorem rpow_threeHalves_pow {c : ℝ} (hc : 0 < c) : (c ^ (3 / 2 : ℝ)) ^ 4 = (c ^ (-6 : ℝ))⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_neg hc.le]; norm_num

private theorem homKernel_pairKernel : HomKernel pairKernel := by
  intro c p hc h1 h2 h3
  unfold pairKernel
  rw [sig_smul hc h1 h2 h3, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [Real.mul_rpow hc.le h1, Real.mul_rpow hc.le h2]
  calc _ = 1 / ((c ^ (3 / 2 : ℝ)) ^ 4 * (p.1 ^ (3 / 2 : ℝ) * p.2.1 ^ (3 / 2 : ℝ) * sig p ^ 2)) := by congr 1; ring
    _ = _ := by rw [rpow_threeHalves_pow hc, one_div, mul_inv, inv_inv, one_div]

private theorem sum_pairKernel : ∀ᵐ q, pairKernel (lengths q) + pairKernel (rot (lengths q)) + pairKernel (rot (rot (lengths q))) = .ofReal (symKernel (lengths q)) := by
  filter_upwards [ae_pos] with q ⟨ha, hb, hd⟩
  have hs : 0 < sig (lengths q) := by unfold sig lengths; positivity
  have hS : sig (lengths q) = ‖q.1‖ ^ (3 / 2 : ℝ) + ‖q.2‖ ^ (3 / 2 : ℝ) + ‖q.1 + q.2‖ ^ (3 / 2 : ℝ) := rfl
  unfold pairKernel symKernel
  simp only [sig_rot]
  simp only [rot]
  generalize sig (lengths q) = S at hs hS
  simp only [lengths]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have hx := Real.rpow_pos_of_pos ha (3 / 2)
  have hy := Real.rpow_pos_of_pos hb (3 / 2)
  have hz := Real.rpow_pos_of_pos hd (3 / 2)
  field_simp
  rw [hS]
  ring

private noncomputable def doubleIntegrand (t : ℝ × ℝ) : ℝ := t.2 / (√t.1 * (1 + t.1 ^ (3 / 2 : ℝ) + t.2 ^ (3 / 2 : ℝ)) ^ 2)

private theorem measurable_doubleIntegrand : Measurable doubleIntegrand := by unfold doubleIntegrand; fun_prop

private theorem snd_nonneg {t : ℝ × ℝ} (ht : t ∈ bipolarSet) : 0 ≤ t.2 := (abs_nonneg _).trans ht.2.1

private theorem kernel_eq_double {t : ℝ × ℝ} (ht : t ∈ bipolarSet) : ENNReal.ofReal (t.1 * t.2) * pairKernel (1, t) = .ofReal (doubleIntegrand t) := by
  have h1 : 0 < t.1 := ht.1
  have h2 := snd_nonneg ht
  have h3 : t.1 ^ (3 / 2 : ℝ) = t.1 * √t.1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h1.le (by norm_num)]; norm_num
  unfold pairKernel doubleIntegrand
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [sig, Real.one_rpow, one_mul]
  have h4 : 0 < 1 + t.1 ^ (3 / 2 : ℝ) + t.2 ^ (3 / 2 : ℝ) := by positivity
  generalize 1 + t.1 ^ (3 / 2 : ℝ) + t.2 ^ (3 / 2 : ℝ) = S at h4
  have h5 := Real.sqrt_pos.2 h1
  rw [h3]
  field_simp

private theorem integrableOn_slice : IntegrableOn (fun t : ℝ => 4 / 3 * (3 / 2 * t ^ (1 / 2 : ℝ)) / (1 + t ^ (3 / 2 : ℝ)) ^ 2) (Ioi 0) := by
  have hcont : Continuous fun t : ℝ => t ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  refine integrableOn_Ioi_deriv_of_nonneg (g := fun t : ℝ => -(4 / 3 * (1 + t ^ (3 / 2 : ℝ))⁻¹)) (l := -(4 / 3 * 0)) ?_ (fun t (ht : 0 < t) => ?_) (fun t (ht : 0 < t) => by positivity) ?_
  · refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.mul ((continuousAt_const.add hcont.continuousAt).inv₀ (by norm_num [Real.zero_rpow]))).neg
  · have h1 := (Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl ht.ne')).const_add 1
    have h2 := ((h1.fun_inv (by positivity)).const_mul (4 / 3)).fun_neg
    convert h2 using 1
    norm_num
    ring
  · exact ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (tendsto_rpow_atTop (by norm_num)))).const_mul (4 / 3)).neg

private theorem lintegral_double_lt_top : ∫⁻ t in bipolarSet, .ofReal (doubleIntegrand t) < ∞ := by
  rw [setLIntegral_bipolarSet measurable_doubleIntegrand.ennreal_ofReal]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_) integrableOn_slice.lintegral_lt_top
  have h1 := Real.sqrt_pos.2 ht
  have h2 : 0 < t ^ (3 / 2 : ℝ) := by positivity
  calc ∫⁻ s in Ioo |t - 1| (t + 1), .ofReal (doubleIntegrand (t, s))
      ≤ ∫⁻ s in Ioo |t - 1| (t + 1), .ofReal (1 / (√t * (1 + t ^ (3 / 2 : ℝ)) ^ 2)) * .ofReal s := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        have hs0 : 0 ≤ s := (abs_nonneg _).trans hs.1.le
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [one_div_mul_eq_div]
        unfold doubleIntegrand
        dsimp only
        have h3 : 0 ≤ s ^ (3 / 2 : ℝ) := by positivity
        exact div_le_div_of_nonneg_left hs0 (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right h3) 2) h1.le)
    _ = .ofReal (1 / (√t * (1 + t ^ (3 / 2 : ℝ)) ^ 2)) * .ofReal (2 * t) := by rw [lintegral_const_mul _ (by fun_prop), lintegral_slice ht]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow]
        congr 1
        field_simp
        rw [Real.sq_sqrt ht.le]
        ring

theorem gammaTwoDouble : GammaTwoDouble.Stmt := by
  have hJ : ∫⁻ t in bipolarSet, .ofReal (t.1 * t.2) * pairKernel (1, t) = ∫⁻ t in bipolarSet, .ofReal (doubleIntegrand t) :=
    setLIntegral_congr_fun measurableSet_bipolarSet fun t ht => kernel_eq_double ht
  have hnn : 0 ≤ᵐ[volume.restrict bipolarSet] doubleIntegrand := by
    refine ae_restrict_of_forall_mem measurableSet_bipolarSet fun t ht => ?_
    have h1 : 0 < t.1 := ht.1
    have h2 := snd_nonneg ht
    simp only [Pi.zero_apply, doubleIntegrand]
    positivity
  refine ⟨⟨measurable_gammaTwoIntegrand.aestronglyMeasurable, ?_⟩, ⟨measurable_doubleIntegrand.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall gammaTwoIntegrand_nonneg), lintegral_gammaTwoIntegrand measurable_pairKernel homKernel_pairKernel sum_pairKernel, hJ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_double_lt_top
  · exact (hasFiniteIntegral_iff_ofReal hnn).2 lintegral_double_lt_top
  · change gammaTwo = 1 / 9 * ∫ t in bipolarSet, doubleIntegrand t
    rw [gammaTwo_eq_kernel measurable_pairKernel homKernel_pairKernel sum_pairKernel, hJ,
      integral_eq_lintegral_of_nonneg_ae hnn measurable_doubleIntegrand.aestronglyMeasurable]

end Phi44Eps.Proofs
