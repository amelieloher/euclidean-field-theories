module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
The integral at paper lines 4602–4609. A Gaussian parameter replaces the spherical
integration. Positivity and the integrable Gaussian marginal justify the interchange.
-/

noncomputable section

open MeasureTheory Real Set
open scoped RealInnerProductSpace

namespace Phi44Eps.Proofs

private lemma integrableProdOfNonneg {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {F : X × Y → ℝ}
    (hm : Measurable F) (hn : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 ≤ F (x, y))
    (hsec : ∀ᵐ y ∂ν, Integrable (fun x => F (x, y)) μ)
    (hmarg : Integrable (fun y => ∫ x, F (x, y) ∂μ) ν) :
    Integrable F (μ.prod ν) := by
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨hsec, hmarg.congr ?_⟩
  filter_upwards [hn] with y hy
  exact integral_congr_ae (hy.mono fun x hx => (Real.norm_of_nonneg hx).symm)

private lemma gammaIntegrandIntegrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * exp (-(b * t))) (Ioi 0) := by
  simpa only [rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1)
      (by linarith) one_pos hb)

private lemma gaussianCosDefect (q : Space) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : Space => exp (-t * ‖x‖ ^ 2) * (1 - cos ⟪q, x⟫)) ∧
    (∫ x : Space, exp (-t * ‖x‖ ^ 2) * (1 - cos ⟪q, x⟫)) =
      (π / t) ^ (3 / 2 : ℝ) * (1 - exp (-(‖q‖ ^ 2 / (4 * t)))) := by
  let G (c : ℂ) (x : Space) := Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2 + c * (⟪q, x⟫ : ℝ))
  have hg (c : ℂ) : Integrable (G c) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa only [Complex.ofReal_re] using ht) c q
  have hre (x : Space) :
      (G (0 : ℂ) x).re - (G Complex.I x).re = exp (-t * ‖x‖ ^ 2) * (1 - cos ⟪q, x⟫) := by
    simp [G, Complex.exp_re, Complex.mul_re, Complex.mul_im, pow_two]
    ring
  have hi (c : ℂ) : Integrable (fun x => (G c x).re) :=
    Complex.reCLM.integrable_comp (hg c)
  simp_rw [← hre]
  refine ⟨(hi 0).sub (hi Complex.I), ?_⟩
  rw [integral_sub (hi 0) (hi Complex.I)]
  change (∫ x, Complex.reCLM (G 0 x)) - (∫ x, Complex.reCLM (G Complex.I x)) = _
  rw [Complex.reCLM.integral_comp_comm (hg 0), Complex.reCLM.integral_comp_comm (hg Complex.I)]
  have he (c : ℂ) : (∫ x, G c x) =
      (π / (t : ℂ)) ^ (3 / 2 : ℂ) * Complex.exp (c ^ 2 * (‖q‖ : ℂ) ^ 2 / (4 * t)) := by
    simpa [G, Space, finrank_euclideanSpace] using
      GaussianFourier.integral_cexp_neg_mul_sq_norm_add
        (b := (t : ℂ)) (by simpa only [Complex.ofReal_re] using ht) c q
  rw [he, he]
  have hc : ((π : ℂ) / (t : ℂ)) ^ (3 / 2 : ℂ) =
      (((π / t) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_div]
    congr 1
    push_cast
    norm_num
  have hI : Complex.I ^ 2 * (‖q‖ : ℂ) ^ 2 / (4 * (t : ℂ)) =
      ((-(‖q‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.I_sq]
    ring
  rw [hc, hI, ← Complex.ofReal_exp]
  simp only [Complex.reCLM_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_div,
    Complex.exp_zero, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private lemma expDefectIntegral {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => t ^ (-7 / 4 : ℝ) * (1 - exp (-(a * t)))) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t ^ (-7 / 4 : ℝ) * (1 - exp (-(a * t)))) =
      (4 / 3) * a ^ (3 / 4 : ℝ) * Gamma (1 / 4) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure ℝ := volume.restrict (Ioc 0 a)
  let F (z : ℝ × ℝ) := z.1 ^ (-3 / 4 : ℝ) * exp (-(z.2 * z.1))
  have hμ : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hν : ∀ᵐ v ∂ν, v ∈ Ioc 0 a := ae_restrict_mem measurableSet_Ioc
  have ht (t : ℝ) (ht : 0 < t) :
      (∫ v, F (t, v) ∂ν) = t ^ (-7 / 4 : ℝ) * (1 - exp (-(a * t))) := by
    have hexp : (∫ v in (0 : ℝ)..a, exp (-(v * t))) = (1 - exp (-(a * t))) / t := by
      have hd (v : ℝ) : HasDerivAt (fun x : ℝ => -exp (-(x * t)) / t) (exp (-(v * t))) v := by
        convert ((((hasDerivAt_id v).mul_const t).neg.exp).neg.div_const t) using 1
        · rfl
        · change exp (-(v * t)) = -(exp (-(v * t)) * -(1 * t)) / t
          field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)]
      · simp
        ring
      · exact (continuous_exp.comp (continuous_id.mul continuous_const).neg).intervalIntegrable _ _
    change (∫ v in Ioc (0 : ℝ) a, t ^ (-3 / 4 : ℝ) * exp (-(v * t))) = _
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ha, hexp]
    rw [show (-7 / 4 : ℝ) = -3 / 4 - 1 by norm_num, rpow_sub_one ht.ne']
    ring
  have hv (v : ℝ) (hv : 0 < v) :
      (∫ t, F (t, v) ∂μ) = v ^ (-1 / 4 : ℝ) * Gamma (1 / 4) := by
    change (∫ t in Ioi (0 : ℝ), t ^ (-3 / 4 : ℝ) * exp (-(v * t))) = _
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 4) (by norm_num) hv
    rw [show (1 / 4 - 1 : ℝ) = -3 / 4 by norm_num] at h
    rw [h, one_div, inv_rpow hv.le, ← rpow_neg hv.le, show (-(1 / 4) : ℝ) = -1 / 4 by ring]
  have hi : Integrable (fun v : ℝ => v ^ (-1 / 4 : ℝ) * Gamma (1 / 4)) ν :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := -1 / 4) (by norm_num))).mul_const _
  have hF : Integrable F (μ.prod ν) :=
    integrableProdOfNonneg (by dsimp only [F]; fun_prop)
      (Filter.Eventually.of_forall fun v => hμ.mono fun t ht =>
        mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)
      (hν.mono fun v hv => by
        change IntegrableOn (fun t : ℝ => t ^ (-3 / 4 : ℝ) * exp (-(v * t))) (Ioi 0)
        simpa only [show (1 / 4 - 1 : ℝ) = -3 / 4 by norm_num] using
          gammaIntegrandIntegrable (a := 1 / 4) (by norm_num) hv.1)
      (hi.congr (hν.mono fun v hz => (hv v hz.1).symm))
  refine ⟨hF.integral_prod_left.congr (hμ.mono fun t hz => ht t hz), ?_⟩
  calc
    _ = ∫ t, (∫ v, F (t, v) ∂ν) ∂μ := integral_congr_ae (hμ.mono fun t hz => (ht t hz).symm)
    _ = ∫ v, (∫ t, F (t, v) ∂μ) ∂ν := integral_integral_swap hF
    _ = ∫ v, v ^ (-1 / 4 : ℝ) * Gamma (1 / 4) ∂ν := integral_congr_ae (hν.mono fun v hz => hv v hz.1)
    _ = _ := by
      rw [integral_mul_const]
      change (∫ v in Ioc (0 : ℝ) a, v ^ (-1 / 4 : ℝ)) * Gamma (1 / 4) = _
      rw [← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl (by norm_num))]
      rw [show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num, zero_rpow (by norm_num), sub_zero]
      ring

private lemma inverseExpDefectIntegral {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => t ^ (-1 / 4 : ℝ) * (1 - exp (-(a / t)))) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t ^ (-1 / 4 : ℝ) * (1 - exp (-(a / t)))) =
      (4 / 3) * a ^ (3 / 4 : ℝ) * Gamma (1 / 4) := by
  let f (t : ℝ) := t ^ (-7 / 4 : ℝ) * (1 - exp (-(a * t)))
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ((|(-1 : ℝ)| * t ^ (-1 - 1 : ℝ)) • f (t ^ (-1 : ℝ))) =
        t ^ (-1 / 4 : ℝ) * (1 - exp (-(a / t))) := by
    simp only [f, abs_neg, abs_one, one_mul, smul_eq_mul]
    rw [← rpow_mul ht.le, rpow_neg_one, div_eq_mul_inv, ← mul_assoc, ← rpow_add ht]
    rw [show (-1 - 1 + (-1) * (-7 * 4⁻¹) : ℝ) = -1 / 4 by norm_num, div_eq_mul_inv a t]
  have hf := expDefectIntegral ha
  exact ⟨((integrableOn_Ioi_comp_rpow_iff f (by norm_num : (-1 : ℝ) ≠ 0)).2 hf.1).congr_fun he
    measurableSet_Ioi, (setIntegral_congr_fun measurableSet_Ioi he).symm.trans
      ((integral_comp_rpow_Ioi f (by norm_num : (-1 : ℝ) ≠ 0)).trans hf.2)⟩

private lemma unnormalizedThreeLine (q : Space) :
    Integrable (fun x : Space => (1 - cos ⟪q, x⟫) / ‖x‖ ^ (9 / 2 : ℝ)) ∧
    (∫ x : Space, (1 - cos ⟪q, x⟫) / ‖x‖ ^ (9 / 2 : ℝ)) =
      π ^ (3 / 2 : ℝ) * ((4 / 3) * (‖q‖ ^ 2 / 4) ^ (3 / 4 : ℝ) * Gamma (1 / 4)) /
        Gamma (9 / 4) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (z : Space × ℝ) :=
    z.2 ^ (5 / 4 : ℝ) * (exp (-z.2 * ‖z.1‖ ^ 2) * (1 - cos ⟪q, z.1⟫))
  let f (x : Space) := (1 - cos ⟪q, x⟫) / ‖x‖ ^ (9 / 2 : ℝ)
  let g (t : ℝ) := t ^ (-1 / 4 : ℝ) * (1 - exp (-((‖q‖ ^ 2 / 4) / t)))
  have hμ : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hg := inverseExpDefectIntegral (a := ‖q‖ ^ 2 / 4) (by positivity)
  have he (t : ℝ) (ht : 0 < t) : (∫ x, F (x, t)) = π ^ (3 / 2 : ℝ) * g t := by
    simp only [F, g, integral_const_mul, (gaussianCosDefect q ht).2]
    rw [div_rpow pi_pos.le ht.le, show ‖q‖ ^ 2 / (4 * t) = (‖q‖ ^ 2 / 4) / t by ring]
    rw [div_eq_mul_inv (π ^ (3 / 2 : ℝ)), ← rpow_neg ht.le]
    have hp : t ^ (5 / 4 : ℝ) * t ^ (-3 / 2 : ℝ) = t ^ (-1 / 4 : ℝ) := by
      rw [← rpow_add ht]
      norm_num
    calc
      _ = π ^ (3 / 2 : ℝ) * ((t ^ (5 / 4 : ℝ) * t ^ (-3 / 2 : ℝ)) *
          (1 - exp (-((‖q‖ ^ 2 / 4) / t)))) := by ring_nf
      _ = _ := by rw [hp]
  have hF : Integrable F ((volume : Measure Space).prod μ) :=
    integrableProdOfNonneg (by dsimp only [F]; fun_prop)
      (hμ.mono fun t ht => Filter.Eventually.of_forall fun x =>
        mul_nonneg (rpow_nonneg ht.le _) (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (cos_le_one _))))
      (hμ.mono fun t ht => (gaussianCosDefect q ht).1.const_mul (t ^ (5 / 4 : ℝ)))
      ((hg.1.const_mul (π ^ (3 / 2 : ℝ))).congr (hμ.mono fun t ht => (he t ht).symm))
  have hx (x : Space) : (∫ t, F (x, t) ∂μ) = Gamma (9 / 4) * f x := by
    by_cases hz : x = 0
    · simp [hz, F, f]
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hz
    have hgamma := integral_rpow_mul_exp_neg_mul_Ioi (a := 9 / 4) (r := ‖x‖ ^ 2)
      (by norm_num) (sq_pos_of_pos hr)
    simp only [F, f, μ, ← mul_assoc, integral_mul_const, neg_mul]
    rw [show (∫ t in Ioi (0 : ℝ), t ^ (5 / 4 : ℝ) * exp (-(t * ‖x‖ ^ 2))) =
        (1 / ‖x‖ ^ 2) ^ (9 / 4 : ℝ) * Gamma (9 / 4) from by
          simpa only [show (9 / 4 - 1 : ℝ) = 5 / 4 by norm_num, mul_comm (‖x‖ ^ 2)] using hgamma]
    rw [one_div, inv_rpow (sq_nonneg _), ← rpow_natCast_mul hr.le,
      show (↑(2 : ℕ) * (9 / 4) : ℝ) = 9 / 2 by norm_num, div_eq_mul_inv]
    ring
  have hpos : 0 < Gamma (9 / 4) := Gamma_pos_of_pos (by norm_num)
  have hfi : Integrable f := by
    have h := hF.integral_prod_left.congr (Filter.Eventually.of_forall hx)
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hpos.ne') f).mp h
  refine ⟨hfi, (eq_div_iff hpos.ne').2 ?_⟩
  calc
    _ = ∫ x, (∫ t, F (x, t) ∂μ) := by
      change (∫ x, f x) * Gamma (9 / 4) = _
      rw [show (fun x => ∫ t, F (x, t) ∂μ) = fun x => Gamma (9 / 4) * f x from funext hx,
        integral_const_mul, mul_comm]
    _ = ∫ t, (∫ x, F (x, t)) ∂μ := integral_integral_swap hF
    _ = ∫ t, π ^ (3 / 2 : ℝ) * g t ∂μ := integral_congr_ae (hμ.mono fun t ht => he t ht)
    _ = _ := by rw [integral_const_mul, hg.2]

private lemma normalizeThreeLine (r : ℝ) (hr : 0 ≤ r) :
    (1 / (2 * π) ^ (9 / 2 : ℝ)) *
        (π ^ (3 / 2 : ℝ) * ((4 / 3) * (r ^ 2 / 4) ^ (3 / 4 : ℝ) * Gamma (1 / 4)) /
          Gamma (9 / 4)) = r ^ (3 / 2 : ℝ) / (15 * π ^ 3) := by
  have hg : Gamma (9 / 4) = (5 / 16) * Gamma (1 / 4) := by
    rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, Gamma_add_one (by norm_num),
      show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Gamma_add_one (by norm_num)]
    ring
  have h2 : (2 : ℝ) ^ (9 / 2 : ℝ) * 4 ^ (3 / 4 : ℝ) = 64 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hπ : π ^ (9 / 2 : ℝ) = π ^ (3 / 2 : ℝ) * π ^ 3 := by
    rw [show (9 / 2 : ℝ) = 3 / 2 + (3 : ℕ) by norm_num, rpow_add_natCast pi_ne_zero]
  rw [hg, mul_rpow (by norm_num : (0 : ℝ) ≤ 2) pi_pos.le,
    div_rpow (sq_nonneg r) (by norm_num : (0 : ℝ) ≤ 4), ← rpow_natCast_mul hr,
    show (↑(2 : ℕ) * (3 / 4) : ℝ) = 3 / 2 by norm_num, hπ]
  have hG := (Gamma_pos_of_pos (s := 1 / 4) (by norm_num)).ne'
  have hp := (rpow_pos_of_pos pi_pos (3 / 2 : ℝ)).ne'
  have h4 := (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (3 / 4 : ℝ)).ne'
  have h₂ := (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (9 / 2 : ℝ)).ne'
  field_simp [pi_ne_zero]
  linear_combination -(15 * r ^ (3 / 2 : ℝ)) * h2

public theorem threeLineIntegral : Phi44Eps.ThreeLineIntegral.Stmt := by
  intro q
  have hi := unnormalizedThreeLine q
  have he (x : Space) : (1 - cos ⟪q, x⟫) / (2 * π * ‖x‖) ^ (9 / 2 : ℝ) =
      (1 / (2 * π) ^ (9 / 2 : ℝ)) * ((1 - cos ⟪q, x⟫) / ‖x‖ ^ (9 / 2 : ℝ)) := by
    rw [mul_rpow (by positivity) (norm_nonneg _), div_mul_eq_div_div, one_div, div_eq_mul_inv]
    ring
  simp_rw [he]
  refine ⟨hi.1.const_mul _, ?_⟩
  rw [integral_const_mul, hi.2, normalizeThreeLine _ (norm_nonneg q)]

end Phi44Eps.Proofs
