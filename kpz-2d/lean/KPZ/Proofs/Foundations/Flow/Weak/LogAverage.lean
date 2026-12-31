module

public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The logarithm of a path average of Gaussian exponentials

For the local expansion of (8.4), subtract the noise at the constant path before
taking the path average. The mean of the logarithm is bounded by the average of
the variances. Jensen's inequality gives a second moment bound of the same order.
-/

open MeasureTheory ProbabilityTheory Filter Set

namespace KPZ.Foundations

private theorem exp_sub_one_le_mul_exp (x : ℝ) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith only [h]

private theorem sq_integral_le {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {f : A → ℝ} (hf : Integrable f Q)
    (hs : Integrable (fun a => f a ^ 2) Q) :
    (∫ a, f a ∂Q) ^ 2 ≤ ∫ a, f a ^ 2 ∂Q :=
  ((show Even 2 by exact ⟨1, rfl⟩).convexOn_pow (𝕜 := ℝ)).map_integral_le
    (continuous_id.pow 2).continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hf hs

private theorem log_average_bounds {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {f : A → ℝ}
    (hf : Integrable f Q) (he : Integrable (fun a => Real.exp (f a)) Q) :
    (∫ a, f a ∂Q) ≤ Real.log (∫ a, Real.exp (f a) ∂Q) ∧
    Real.log (∫ a, Real.exp (f a) ∂Q) ≤ ∫ a, Real.exp (f a) - 1 ∂Q := by
  have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => mem_univ _) hf he
  have hp := (Real.exp_pos _).trans_le h
  refine ⟨(Real.le_log_iff_exp_le hp).2 h, ?_⟩
  rw [integral_sub he (integrable_const 1), integral_const, probReal_univ, one_smul]
  exact Real.log_le_sub_one_of_pos hp

private theorem integrable_prod_nonneg_of_bound {A Ω : Type*} [MeasurableSpace A]
    [MeasurableSpace Ω] {Q : Measure A} {P : Measure Ω}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {f : A × Ω → ℝ}
    (hm : Measurable f) (hn : ∀ p, 0 ≤ f p)
    (hi : ∀ a, Integrable (fun ω => f (a, ω)) P) {M : ℝ}
    (hb : ∀ a, (∫ ω, f (a, ω) ∂P) ≤ M) :
    Integrable f (Q.prod P) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨Eventually.of_forall hi, ?_⟩
  refine (integrable_const M).mono' (hm.norm.stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  have he (ω : Ω) : ‖f (a, ω)‖ = f (a, ω) := Real.norm_of_nonneg (hn _)
  rw [integral_congr_ae (Eventually.of_forall he),
    Real.norm_of_nonneg (integral_nonneg fun ω => hn (a, ω))]
  exact hb a

/-- Gaussian averaging with a deterministic probability law for the test functions. -/
public theorem flowWeak_log_gaussian_average
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] {Q : Measure A}
    [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : ENNReal} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {k : A → NoiseSpace l} (hk : Measurable k) {V : ℝ}
    (hV : ∀ a, ‖k a‖ ^ 2 ≤ V) :
    let L := fun ω => Real.log (∫ a, Real.exp (ξ (k a) ω) ∂Q)
    let m := ∫ a, ‖k a‖ ^ 2 ∂Q
    MemLp L 2 P ∧ (0 ≤ ∫ ω, L ω ∂P) ∧
      (∫ ω, L ω ∂P) ≤ Real.exp (V / 2) / 2 * m ∧
      (∫ ω, L ω ^ 2 ∂P) ≤ (1 + 2 * Real.exp (2 * V)) * m := by
  dsimp only
  let Z : A × Ω → ℝ := fun p => ξ (k p.1) p.2
  let U : A × Ω → ℝ := fun p => Real.exp (Z p) - 1
  let L : Ω → ℝ := fun ω => Real.log (∫ a, Real.exp (Z (a, ω)) ∂Q)
  let m : ℝ := ∫ a, ‖k a‖ ^ 2 ∂Q
  change MemLp L 2 P ∧ (0 ≤ ∫ ω, L ω ∂P) ∧
    (∫ ω, L ω ∂P) ≤ Real.exp (V / 2) / 2 * m ∧
    (∫ ω, L ω ^ 2 ∂P) ≤ (1 + 2 * Real.exp (2 * V)) * m
  have hmZ : Measurable Z := hξ.measurable_uncurry.comp
    ((hk.comp measurable_fst).prodMk measurable_snd)
  have hmU : Measurable U := (Real.continuous_exp.measurable.comp hmZ).sub_const 1
  have hZ₂ (a : A) : Integrable (fun ω => Z (a, ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq (hmZ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).1
      (hξ.isGaussianProcess.hasGaussianLaw_eval (k a)).memLp_two
  have hEZ₂ (a : A) : (∫ ω, Z (a, ω) ^ 2 ∂P) = ‖k a‖ ^ 2 := by
    simpa only [Z, pow_two, real_inner_self_eq_norm_mul_norm] using hξ.integral_mul (k a) (k a)
  have hscale (a : A) : ξ ((2 : ℝ) • k a) =ᵐ[P] fun ω => 2 * Z (a, ω) := by
    have hz : ξ 0 =ᵐ[P] fun _ => (0 : ℝ) := by
      filter_upwards [hξ.ae_eval_smul_add 1 0 0] with ω h
      simp only [one_smul, add_zero, one_mul] at h
      linarith only [h]
    filter_upwards [hξ.ae_eval_smul_add 2 (k a) 0, hz] with ω h h0
    simpa only [add_zero, h0, Z] using h
  have he₂ (a : A) : Integrable (fun ω => Real.exp (2 * Z (a, ω))) P :=
    (hξ.integrable_exp_eval ((2 : ℝ) • k a)).congr ((hscale a).fun_comp Real.exp)
  have hEe₂ (a : A) : (∫ ω, Real.exp (2 * Z (a, ω)) ∂P) =
      Real.exp (2 * ‖k a‖ ^ 2) := by
    have heq : (∫ ω, Real.exp (ξ ((2 : ℝ) • k a) ω) ∂P) =
        ∫ ω, Real.exp (2 * Z (a, ω)) ∂P := integral_congr_ae ((hscale a).fun_comp Real.exp)
    rw [← heq, hξ.integral_exp_eval]
    congr 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hexp (a : A) : Integrable (fun ω => Real.exp (Z (a, ω))) P :=
    hξ.integrable_exp_eval (k a)
  have hUeq (a : A) (ω : Ω) : U (a, ω) ^ 2 =
      (Real.exp (2 * Z (a, ω)) - 2 * Real.exp (Z (a, ω))) + 1 := by
    have hex : Real.exp (2 * Z (a, ω)) = Real.exp (Z (a, ω)) ^ 2 := by
      rw [two_mul, Real.exp_add, pow_two]
    rw [hex]
    dsimp only [U]
    ring
  have hUfun (a : A) : (fun ω => U (a, ω) ^ 2) =
      ((fun ω => Real.exp (2 * Z (a, ω))) - (fun ω => 2 * Real.exp (Z (a, ω)))) +
        (fun _ => 1) := funext (hUeq a)
  have hU₂ (a : A) : Integrable (fun ω => U (a, ω) ^ 2) P := by
    rw [hUfun]
    exact ((he₂ a).sub ((hexp a).const_mul 2)).add (integrable_const 1)
  have hEU₂ (a : A) : (∫ ω, U (a, ω) ^ 2 ∂P) ≤
      (2 * Real.exp (2 * V)) * ‖k a‖ ^ 2 := by
    calc
      (∫ ω, U (a, ω) ^ 2 ∂P) =
          Real.exp (2 * ‖k a‖ ^ 2) - 2 * Real.exp (‖k a‖ ^ 2 / 2) + 1 := by
        have hE : (∫ ω, Real.exp (Z (a, ω)) ∂P) = Real.exp (‖k a‖ ^ 2 / 2) :=
          hξ.integral_exp_eval (k a)
        simp only [hUeq]
        have hadd := integral_add ((he₂ a).sub ((hexp a).const_mul 2))
          (integrable_const (1 : ℝ) (μ := P))
        have hsub := integral_sub (he₂ a) ((hexp a).const_mul 2)
        calc
          _ = (∫ ω, Real.exp (2 * Z (a, ω)) - 2 * Real.exp (Z (a, ω)) ∂P) +
              ∫ _ : Ω, (1 : ℝ) ∂P := by
            simpa only [Pi.add_apply, Pi.sub_apply] using hadd
          _ = _ := by
            rw [hsub, integral_const_mul, hEe₂, hE, integral_const, probReal_univ, one_smul]
      _ ≤ Real.exp (2 * ‖k a‖ ^ 2) - 1 := by
        linarith only [Real.one_le_exp (show 0 ≤ ‖k a‖ ^ 2 / 2 by positivity)]
      _ ≤ 2 * ‖k a‖ ^ 2 * Real.exp (2 * ‖k a‖ ^ 2) := exp_sub_one_le_mul_exp _
      _ ≤ _ := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hV a]))
            (by norm_num)) (sq_nonneg _)
  have hZsq : Integrable (fun p => Z p ^ 2) (Q.prod P) :=
    integrable_prod_nonneg_of_bound (hmZ.pow_const _) (fun _ => sq_nonneg _) hZ₂
      (fun a => (hEZ₂ a).le.trans (hV a))
  have hUsq : Integrable (fun p => U p ^ 2) (Q.prod P) :=
    integrable_prod_nonneg_of_bound (hmU.pow_const _) (fun _ => sq_nonneg _) hU₂
      (fun a => (hEU₂ a).trans (mul_le_mul_of_nonneg_left (hV a) (by positivity)))
  have hZi : Integrable Z (Q.prod P) :=
    ((memLp_two_iff_integrable_sq hmZ.aestronglyMeasurable).2 hZsq).integrable (by norm_num)
  have hUi : Integrable U (Q.prod P) :=
    ((memLp_two_iff_integrable_sq hmU.aestronglyMeasurable).2 hUsq).integrable (by norm_num)
  have hEm : Measurable (fun ω => ∫ a, Real.exp (Z (a, ω)) ∂Q) :=
    ((Real.continuous_exp.measurable.comp hmZ).stronglyMeasurable.integral_prod_left'
      (μ := Q)).measurable
  have hLm : Measurable L := Real.measurable_log.comp hEm
  have hbounds : ∀ᵐ ω ∂P, (∫ a, Z (a, ω) ∂Q) ≤ L ω ∧ L ω ≤ ∫ a, U (a, ω) ∂Q := by
    filter_upwards [hZi.prod_left_ae, hUi.prod_left_ae] with ω hz hu
    have he : Integrable (fun a => Real.exp (Z (a, ω))) Q := by
      convert hu.add (integrable_const (1 : ℝ)) using 1
      ext a
      simp only [U, Pi.add_apply, sub_add_cancel]
    exact log_average_bounds hz he
  have hLs : ∀ᵐ ω ∂P, L ω ^ 2 ≤ ∫ a, (Z (a, ω) ^ 2 + U (a, ω) ^ 2) ∂Q := by
    filter_upwards [hbounds, hZi.prod_left_ae, hUi.prod_left_ae, hZsq.prod_left_ae,
      hUsq.prod_left_ae] with ω h hz hu hzs hus
    rw [integral_add hzs hus]
    have hzle := sq_integral_le hz hzs
    have hule := sq_integral_le hu hus
    by_cases hL : 0 ≤ L ω
    · have hsq := pow_le_pow_left₀ hL h.2 2
      linarith only [hsq, hule, integral_nonneg (μ := Q) (fun a => sq_nonneg (Z (a, ω)))]
    · have hsq := pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge hL)) (neg_le_neg h.1) 2
      simp only [neg_sq] at hsq
      linarith only [hsq, hzle, integral_nonneg (μ := Q) (fun a => sq_nonneg (U (a, ω)))]
  have hB := (hZsq.add hUsq).integral_prod_right
  have hLsq : Integrable (fun ω => L ω ^ 2) P := by
    refine hB.mono' ((hLm.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [hLs] with ω h
    simpa only [Real.norm_of_nonneg (sq_nonneg (L ω)), Pi.add_apply] using h
  have hLp := (memLp_two_iff_integrable_sq hLm.aestronglyMeasurable).2 hLsq
  have hLi := hLp.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hmi : Integrable (fun a => ‖k a‖ ^ 2) Q := by
    simpa only [hEZ₂] using hZsq.integral_prod_left
  have hEU (a : A) : (∫ ω, U (a, ω) ∂P) = Real.exp (‖k a‖ ^ 2 / 2) - 1 := by
    change (∫ ω, Real.exp (ξ (k a) ω) - 1 ∂P) = _
    rw [integral_sub (hξ.integrable_exp_eval _) (integrable_const _),
      hξ.integral_exp_eval, integral_const, probReal_univ, one_smul]
  refine ⟨hLp, ?_, ?_, ?_⟩
  · have hb := integral_mono_ae hZi.integral_prod_right hLi
      (hbounds.mono fun _ h => h.1)
    rw [← integral_prod_symm Z hZi, integral_prod Z hZi] at hb
    simpa only [Z, hξ.integral_eq_zero, integral_zero] using hb
  · calc
      (∫ ω, L ω ∂P) ≤ ∫ ω, ∫ a, U (a, ω) ∂Q ∂P :=
        integral_mono_ae hLi hUi.integral_prod_right (hbounds.mono fun _ h => h.2)
      _ = ∫ a, (Real.exp (‖k a‖ ^ 2 / 2) - 1) ∂Q := by
        rw [← integral_prod_symm U hUi, integral_prod U hUi]
        exact integral_congr_ae (Eventually.of_forall hEU)
      _ ≤ Real.exp (V / 2) / 2 * m := by
        rw [← integral_const_mul]
        have hi : Integrable (fun a => Real.exp (‖k a‖ ^ 2 / 2) - 1) Q :=
          hUi.integral_prod_left.congr (Eventually.of_forall hEU)
        apply integral_mono hi (hmi.const_mul _)
        intro a
        calc
            _ ≤ (‖k a‖ ^ 2 / 2) * Real.exp (‖k a‖ ^ 2 / 2) := exp_sub_one_le_mul_exp _
            _ ≤ (‖k a‖ ^ 2 / 2) * Real.exp (V / 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hV a])) (by positivity)
            _ = _ := by ring
  · calc
      (∫ ω, L ω ^ 2 ∂P) ≤ ∫ ω, ∫ a, (Z (a, ω) ^ 2 + U (a, ω) ^ 2) ∂Q ∂P :=
        integral_mono_ae hLsq hB hLs
      _ = ∫ a, ∫ ω, (Z (a, ω) ^ 2 + U (a, ω) ^ 2) ∂P ∂Q := by
        exact (integral_integral_swap (f := fun a ω => Z (a, ω) ^ 2 + U (a, ω) ^ 2)
          ((hZsq.add hUsq).congr (Eventually.of_forall fun p => Pi.add_apply _ _ p))).symm
      _ ≤ (1 + 2 * Real.exp (2 * V)) * m := by
        rw [← integral_const_mul]
        apply integral_mono_ae (hZsq.add hUsq).integral_prod_left (hmi.const_mul _)
        filter_upwards with a
        change (∫ ω, Z (a, ω) ^ 2 + U (a, ω) ^ 2 ∂P) ≤ _
        rw [integral_add (hZ₂ a) (hU₂ a), hEZ₂]
        linarith only [hEU₂ a]

end KPZ.Foundations
