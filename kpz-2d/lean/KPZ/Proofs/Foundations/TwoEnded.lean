module

public import KPZ.Proofs.Foundations.TwoEnded.Forms
public import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Moments of the two-ended height

The mass has mean one, and its reciprocal is bounded by the bridge mean of the reciprocal
weight. The latter has a finite Gaussian mean, as in Step 2 of the proof of Lemma 8.2. These two
bounds give all finite moments of the log mass.
-/

namespace KPZ.Foundations

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem lintegral_inv_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {U : α → ℝ} (hU : Measurable U) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (U x)) ∂μ)⁻¹ ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (-U x)) ∂μ := by
  let f (x : α) := ENNReal.ofReal (Real.exp (U x))
  let g (x : α) := ENNReal.ofReal (Real.exp (-U x))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp hU.exp
  have hg : Measurable g := ENNReal.measurable_ofReal.comp hU.neg.exp
  have hfpos : 0 < ∫⁻ x, f x ∂μ := by
    rw [lintegral_pos_iff_support hf, show Function.support f = univ from
      eq_univ_of_forall fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos (U x))).ne', measure_univ]
    exact one_pos
  have hgpos : 0 < ∫⁻ x, g x ∂μ := by
    rw [lintegral_pos_iff_support hg, show Function.support g = univ from
      eq_univ_of_forall fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos (-U x))).ne', measure_univ]
    exact one_pos
  apply (ENNReal.inv_le_iff_le_mul (fun _ => hfpos.ne') (fun _ => hgpos.ne')).2
  have h := ENNReal.lintegral_mul_norm_pow_le hf.aemeasurable hg.aemeasurable
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) (μ := μ)
  have he (x : α) : f x * g x = 1 := by
    dsimp only [f, g]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  simp_rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), he,
    ENNReal.one_rpow, lintegral_one, measure_univ] at h
  have h' := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [ENNReal.one_rpow, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] using h'

private theorem inverse_weight_mean (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {I : Set ℝ} (hI : MeasurableSet I) (hIf : volume I < ⊤) (X : Path) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp
      (-(ξ (pathProfile η d v l I X) ω - pairPotential η d v 0 * (volume I).toReal / 2))) ∂P) =
        ENNReal.ofReal (Real.exp (pairPotential η d v 0 * (volume I).toReal)) := by
  let f := pathProfile η d v l I X
  let c := pairPotential η d v 0 * (volume I).toReal
  have hh : ‖f‖ ^ 2 = c := by
    rw [← real_inner_self_eq_norm_sq, Profile.inner_profile η hd hv
      ((ENNReal.ofReal_pos.2 hd).trans_le hdl) hI hIf hI hIf]
    simp only [inter_self, sub_self, setIntegral_const, smul_eq_mul, measureReal_def,
      periodize_pairPotential_zero η v hd hdl, c, mul_comm]
  have hi : Integrable (fun ω => Real.exp ((-1 : ℝ) * ξ f ω)) P :=
    (hξ.hasLaw_eval f).integrable_comp (integrable_exp_mul_gaussianReal (-1))
  have hm : (∫ ω, Real.exp ((-1 : ℝ) * ξ f ω) ∂P) = Real.exp (c / 2) := by
    change mgf (ξ f) P (-1) = _
    rw [mgf_gaussianReal (hξ.hasLaw_eval f), Real.coe_toNNReal _ (sq_nonneg _), hh]
    congr 1
    ring
  change (∫⁻ ω, ENNReal.ofReal (Real.exp (-(ξ f ω - c / 2))) ∂P) = _
  have he (ω : Ω) : Real.exp (-(ξ f ω - c / 2)) =
      Real.exp (c / 2) * Real.exp ((-1 : ℝ) * ξ f ω) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  have hi' := hi.const_mul (Real.exp (c / 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    integral_const_mul, hm, ← Real.exp_add, add_halves]

private theorem moment_bound (a q : ℝ) (hq : 0 < q) :
    |a| ^ q ≤ q ^ q * (Real.exp a + Real.exp (-a)) := by
  have he : |a| ≤ Real.exp |a| ^ q⁻¹ * q := by
    have h := Real.log_le_rpow_div (Real.exp_pos |a|).le (inv_pos.mpr hq)
    rwa [Real.log_exp, div_inv_eq_mul] at h
  calc
    _ ≤ (Real.exp |a| ^ q⁻¹ * q) ^ q := Real.rpow_le_rpow (abs_nonneg _) he hq.le
    _ = Real.exp |a| * q ^ q := by
      rw [Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos _).le _) hq.le,
        Real.rpow_inv_rpow (Real.exp_pos _).le hq.ne']
    _ ≤ _ := by
      rw [mul_comm (Real.exp |a|)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hq.le _)
      rcases le_total 0 a with ha | ha
      · rw [abs_of_nonneg ha]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos ha]
        exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- All finite moments of the two-ended height exist under every white noise. -/
public theorem twoEndedIntegrable : TwoEndedIntegrable.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ s t hst x y p hp
  let I := Icc (s + 1) (t - 1)
  have hI : MeasurableSet I := measurableSet_Icc
  have hIf : volume I < ⊤ := (Metric.isBounded_Icc _ _).measure_lt_top
  let μ := bridge s t x y
  let F := twoEndedHeight η d v ξ s t x y
  let M := twoEndedMass η d v ξ s t x y
  have hc := twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s t hst
  have hF : Measurable F := hc.2.1 x y
  rcases eq_or_ne p 0 with rfl | hp₀
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hF.aestronglyMeasurable
  have hmean : ∫⁻ ω, M ω ∂P = 1 :=
    (massMeanOne η d v l hd hv hdl Ω P ξ hξ I hI s t (by linarith)
      (Measure.dirac (x, y)) inferInstance).2
  let U (X : Path) (ω : Ω) :=
    ξ (pathProfile η d v l I X) ω - pairPotential η d v 0 * (volume I).toReal / 2
  have hU : Measurable (Function.uncurry U) :=
    (hξ.measurable_uncurry.comp
      (((Profile.continuous_profile η hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl)
        hI hIf).measurable.comp measurable_fst).prodMk measurable_snd)).sub_const _
  have hM (ω : Ω) : M ω = ∫⁻ X, ENNReal.ofReal (Real.exp (U X ω)) ∂μ := by
    dsimp only [M]
    rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
    have hi : I ∩ Icc s t = I := inter_eq_left.mpr
      (Icc_subset_Icc (by linarith) (by linarith))
    change (∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X ω) ∂μ) = _
    rw [hi]
    rfl
  have hinv : (∫⁻ ω, (M ω)⁻¹ ∂P) < ⊤ := by
    have hW : Measurable (fun z : Path × Ω => ENNReal.ofReal (Real.exp (-U z.1 z.2))) :=
      ENNReal.measurable_ofReal.comp hU.neg.exp
    calc
      _ ≤ ∫⁻ ω, ∫⁻ X, ENNReal.ofReal (Real.exp (-U X ω)) ∂μ ∂P := by
        apply lintegral_mono
        intro ω
        dsimp only
        rw [hM]
        exact lintegral_inv_le μ (hU.of_uncurry_right)
      _ = ∫⁻ X, ∫⁻ ω, ENNReal.ofReal (Real.exp (-U X ω)) ∂P ∂μ :=
        lintegral_lintegral_swap (hW.comp measurable_swap).aemeasurable
      _ = ENNReal.ofReal (Real.exp (pairPotential η d v 0 * (volume I).toReal)) := by
        simp_rw [show ∀ X, (∫⁻ ω, ENNReal.ofReal (Real.exp (-U X ω)) ∂P) = _ from
          inverse_weight_mean η hξ hd hv hdl hI hIf]
        simp only [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hFpos : (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω)) ∂P) < ⊤ := by
    rw [lintegral_congr_ae (hc.1.mono fun ω hω => (hω x y).symm), hmean]
    exact ENNReal.one_lt_top
  have hFneg : (∫⁻ ω, ENNReal.ofReal (Real.exp (-F ω)) ∂P) < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr_ae (hc.1.mono fun ω hω => ?_)) hinv
    dsimp only
    rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
    exact congrArg Inv.inv (hω x y).symm
  let q := p.toReal
  have hq : 0 < q := ENNReal.toReal_pos hp₀ hp
  change eLpNorm F p P < ⊤
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hp hF.aestronglyMeasurable).2
  have hb : Measurable (fun ω => ENNReal.ofReal (Real.exp (F ω))) :=
    ENNReal.measurable_ofReal.comp hF.exp
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (q ^ q) *
        (ENNReal.ofReal (Real.exp (F ω)) + ENNReal.ofReal (Real.exp (-F ω))) ∂P := by
      refine lintegral_mono fun ω => ?_
      dsimp only
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hq.le _)]
      exact ENNReal.ofReal_le_ofReal (moment_bound (F ω) q hq)
    _ < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hb]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hFpos, hFneg⟩)

end

end KPZ.Foundations
