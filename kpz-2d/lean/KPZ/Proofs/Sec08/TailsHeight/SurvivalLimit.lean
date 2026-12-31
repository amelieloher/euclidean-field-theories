module

public import KPZ.Proofs.Sec08.TailsHeight.ProjectedSurvival
import KPZ.Proofs.Sec08.TailsHeight.MassLimit
import KPZ.Proofs.Sec08.TailsHeight.RatioLimit
import KPZ.Proofs.Sec08.TailsHeight.Projection
import KPZ.Proofs.Foundations.Law.Approx
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the Gaussian projection in the survival formula

For each frozen mesh, the (L^1) limits of the numerator and denominator
give convergence of the truncated quotient in Step 3 of the proof of Lemma 8.2.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.TailsHeight

noncomputable section

private def translatedPrior {n : ℕ} (q : (Fin n → Plane) → ℝ≥0∞) (a : Fin n → Plane) :
    Measure (Fin n → Plane) :=
  volume.withDensity (fun u => q (a + u))

private theorem prior_probability {n : ℕ} {q : (Fin n → Plane) → ℝ≥0∞}
    (hq1 : ∫⁻ u, q u = 1) (a : Fin n → Plane) :
    IsProbabilityMeasure (translatedPrior q a) := by
  constructor
  rw [translatedPrior, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_add_left_eq_self q a, hq1]

section
variable {n : ℕ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
  {q : (Fin n → Plane) → ℝ≥0∞} (hq : Measurable q)

private def ratio (q : (Fin n → Plane) → ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ)
    (c z : ℝ) (f : (Fin n → Plane) → NoiseSpace l) (a : Fin n → Plane) (ω : Ω) : ℝ :=
  testWeight ξ c (f 0) ω / max (Real.exp z) (testMass ξ c (translatedPrior q a) f ω)

include hξ hq

omit [IsProbabilityMeasure P] in
private theorem lintegral_translated_weight {f : (Fin n → Plane) → NoiseSpace l}
    (hf : Measurable f) (c : ℝ) :
    Measurable (fun p : (Fin n → Plane) × Ω => ∫⁻ u, q (p.1 + u) *
      ENNReal.ofReal (testWeight ξ c (f u) p.2)) := by
  have hw : Measurable (fun p : (Fin n → Plane) × Ω => testWeight ξ c (f p.1) p.2) :=
    ((Foundations.Law.measurable_eval hξ hf).sub_const c).exp
  exact (((hq.comp (measurable_fst.fst.add measurable_snd))).mul
    (ENNReal.measurable_ofReal.comp (hw.comp (measurable_snd.prodMk measurable_fst.snd)))).lintegral_prod_right'

omit [IsProbabilityMeasure P] in
private theorem testMass_prior_eq_toReal {f : (Fin n → Plane) → NoiseSpace l}
    (hf : Measurable f) (c : ℝ) (a : Fin n → Plane) (ω : Ω) :
    testMass ξ c (translatedPrior q a) f ω =
      (∫⁻ u, q (a + u) * ENNReal.ofReal (testWeight ξ c (f u) ω)).toReal := by
  have hw : Measurable (fun u => testWeight ξ c (f u) ω) :=
    (((hξ.measurable_uncurry.of_uncurry_right (y := ω)).comp hf).sub_const c).exp
  unfold testMass translatedPrior
  have hh : ∀ u, 0 ≤ testWeight ξ c (f u) ω := fun _ => (Real.exp_pos _).le
  have hqa : Measurable (fun u => q (a + u)) := hq.comp (measurable_const.add measurable_id)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh) hw.aestronglyMeasurable,
    lintegral_withDensity_eq_lintegral_mul volume hqa hw.ennreal_ofReal]
  rfl

omit [IsProbabilityMeasure P] in
private theorem measurable_ratio {f : (Fin n → Plane) → NoiseSpace l} (hf : Measurable f)
    (c z : ℝ) : Measurable (Function.uncurry (ratio q ξ c z f)) := by
  have hw : Measurable (fun p : (Fin n → Plane) × Ω => testWeight ξ c (f p.1) p.2) :=
    ((Foundations.Law.measurable_eval hξ hf).sub_const c).exp
  change Measurable (fun p : (Fin n → Plane) × Ω => testWeight ξ c (f 0) p.2 /
    max (Real.exp z) (testMass ξ c (translatedPrior q p.1) f p.2))
  simp_rw [testMass_prior_eq_toReal hξ hq hf c]
  have hW : Measurable (testWeight ξ c (f 0)) := hw.comp (measurable_const.prodMk measurable_id)
  exact (hW.comp measurable_snd).div
    (measurable_const.max ((lintegral_translated_weight hξ hq hf c).ennreal_toReal))

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] hξ hq in
private theorem ratio_nonneg {f : (Fin n → Plane) → NoiseSpace l}
    (c z : ℝ) (a : Fin n → Plane) (ω : Ω) : 0 ≤ ratio q ξ c z f a ω :=
  div_nonneg (Real.exp_pos _).le ((Real.exp_pos z).le.trans (le_max_left _ _))

omit [IsProbabilityMeasure P] in
private theorem integral_ratio_dom {f : (Fin n → Plane) → NoiseSpace l}
    (hf : Measurable f) (c z R : ℝ) (hR : ‖f 0‖ ≤ R) (a : Fin n → Plane) :
    Integrable (ratio q ξ c z f a) P ∧
      (∫ ω, ratio q ξ c z f a ω ∂P) ≤ Real.exp (R ^ 2 / 2 - c) / Real.exp z := by
  have hi : Integrable (testWeight ξ c (f 0)) P := by
    unfold testWeight
    simp only [sub_eq_add_neg, Real.exp_add]
    exact (hξ.integrable_exp_eval _).mul_const _
  have hh (ω : Ω) : ratio q ξ c z f a ω ≤ testWeight ξ c (f 0) ω / Real.exp z :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos z) (le_max_left _ _)
  have hr : Integrable (ratio q ξ c z f a) P := (hi.div_const _).mono'
    ((measurable_ratio hξ hq hf c z).of_uncurry_left (x := a)).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (ratio_nonneg c z a ω)).trans_le (hh ω))
  refine ⟨hr, (integral_mono hr (hi.div_const _) hh).trans ?_⟩
  rw [integral_div, integral_testWeight hξ]
  apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have hs := pow_le_pow_left₀ (norm_nonneg _) hR 2
  linarith only [hs]

private theorem translatedSurvival_real {f : (Fin n → Plane) → NoiseSpace l}
    (hf : Measurable f) (c z R : ℝ) (hR : ∀ u, ‖f u‖ ≤ R)
    (hq1 : ∫⁻ u, q u = 1) :
    (translatedSurvival P ξ q c f z).toReal =
      ∫ a, ∫ ω, ratio q ξ c z f a ω ∂P ∂translatedPrior q 0 := by
  have hq₀ : Measurable (fun u => q (0 + u)) := by simpa only [zero_add] using hq
  have hRmeas : AEStronglyMeasurable (fun a => ∫ ω, ratio q ξ c z f a ω ∂P) (translatedPrior q 0) :=
    (measurable_ratio hξ hq hf c z).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hrnon (a : Fin n → Plane) : 0 ≤ ∫ ω, ratio q ξ c z f a ω ∂P :=
    integral_nonneg (ratio_nonneg c z a)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hrnon) hRmeas]
  unfold translatedPrior
  have hm : Measurable (fun a => ENNReal.ofReal (∫ ω, ratio q ξ c z f a ω ∂P)) :=
    (measurable_ratio hξ hq hf c z).stronglyMeasurable.integral_prod_right'.measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume hq₀ hm]
  unfold translatedSurvival
  congr 1
  apply lintegral_congr
  intro a
  change q a * _ = q (0 + a) * _
  rw [zero_add]
  change q a * _ = q a * ENNReal.ofReal (∫ ω, ratio q ξ c z f a ω ∂P)
  rw [ofReal_integral_eq_lintegral_ofReal (integral_ratio_dom hξ hq hf c z R (hR 0) a).1
    (ae_of_all _ (ratio_nonneg c z a))]
  apply congrArg (q a * ·)
  let : IsProbabilityMeasure (translatedPrior q a) := prior_probability hq1 a
  have h := ae_testMass_eq_lintegral (μ := translatedPrior q a) hξ hf c R hR
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  have hB' : ENNReal.ofReal (testMass ξ c (translatedPrior q a) f ω) =
      ∫⁻ u, q (a + u) * ENNReal.ofReal (testWeight ξ c (f u) ω) := by
    rw [hω, translatedPrior, lintegral_withDensity_eq_lintegral_mul]
    · rfl
    · exact hq.comp (measurable_const.add measurable_id)
    · exact ENNReal.measurable_ofReal.comp
        (((hξ.measurable_uncurry.of_uncurry_right (y := ω)).comp hf).sub_const c).exp
  rw [← hB']
  unfold ratio
  rw [ENNReal.ofReal_div_of_pos ((Real.exp_pos z).trans_le (le_max_left _ _)),
    ENNReal.ofReal_max]

private theorem ratio_limit {f : ℕ → (Fin n → Plane) → NoiseSpace l}
    {g : (Fin n → Plane) → NoiseSpace l} (hf : ∀ j, Measurable (f j)) (hg : Measurable g)
    (c z R : ℝ) (hR : ∀ j u, ‖f j u‖ ≤ R) (hgR : ∀ u, ‖g u‖ ≤ R)
    (hlim : ∀ u, Tendsto (fun j => f j u) atTop (𝓝 (g u))) (hq1 : ∫⁻ u, q u = 1)
    (a : Fin n → Plane) :
    Tendsto (fun j => ∫ ω, ratio q ξ c z (f j) a ω ∂P) atTop
      (𝓝 (∫ ω, ratio q ξ c z g a ω ∂P)) := by
  let μ := translatedPrior q a
  let : IsProbabilityMeasure μ := prior_probability hq1 a
  have hw (u : NoiseSpace l) : Integrable (testWeight ξ c u) P := by
    unfold testWeight
    simp only [sub_eq_add_neg, Real.exp_add]
    exact (hξ.integrable_exp_eval u).mul_const _
  have hb (j : ℕ) : Measurable (testMass ξ c μ (f j)) := by
    simp_rw [show testMass ξ c μ (f j) = _ from funext (testMass_prior_eq_toReal hξ hq (hf j) c a)]
    exact ((lintegral_translated_weight hξ hq (hf j) c).comp
      (measurable_const.prodMk measurable_id)).ennreal_toReal
  have hg' : Measurable (testMass ξ c μ g) := by
    simp_rw [show testMass ξ c μ g = _ from funext (testMass_prior_eq_toReal hξ hq hg c a)]
    exact ((lintegral_translated_weight hξ hq hg c).comp
      (measurable_const.prodMk measurable_id)).ennreal_toReal
  have hbi (j : ℕ) : Integrable (fun ω => |testMass ξ c μ (f j) ω - testMass ξ c μ g ω|) P :=
    ((integrable_testMass hξ (hf j) c R (hR j)).sub (integrable_testMass hξ hg c R hgR)).norm
  exact tendsto_integral_truncated_ratio (fun j => hw (f j 0)) (hw (g 0)) hb hg'
    (tendsto_integral_abs_weight_sub hξ c (hlim 0))
    (tendsto_integral_abs_mass_sub (μ := μ) hξ hf hg c R hR hgR hlim) hbi (Real.exp_pos _)

/-- The averaged translated quotient is stable under uniformly bounded pointwise
convergence in the Hilbert space of tests. -/
public theorem translatedSurvival_tendsto {f : ℕ → (Fin n → Plane) → NoiseSpace l}
    {g : (Fin n → Plane) → NoiseSpace l} (hf : ∀ j, Measurable (f j)) (hg : Measurable g)
    (c z R : ℝ) (hR : ∀ j u, ‖f j u‖ ≤ R) (hgR : ∀ u, ‖g u‖ ≤ R)
    (hlim : ∀ u, Tendsto (fun j => f j u) atTop (𝓝 (g u))) (hq1 : ∫⁻ u, q u = 1) :
    Tendsto (fun j => (translatedSurvival P ξ q c (f j) z).toReal) atTop
      (𝓝 (translatedSurvival P ξ q c g z).toReal) := by
  let : IsProbabilityMeasure (translatedPrior q 0) := prior_probability hq1 0
  simp_rw [translatedSurvival_real hξ hq (hf _) c z R (hR _) hq1,
    translatedSurvival_real hξ hq hg c z R hgR hq1]
  apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp (R ^ 2 / 2 - c) / Real.exp z)
    (fun j => (measurable_ratio hξ hq (hf j) c z).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (integrable_const _) (fun j => ae_of_all _ fun a => ?_)
    (ae_of_all _ fun a => ratio_limit hξ hq hf hg c z R hR hgR hlim hq1 a)
  change ‖∫ ω, ratio q ξ c z (f j) a ω ∂P‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg (ratio_nonneg c z a))]
  exact (integral_ratio_dom hξ hq (hf j) c z R (hR j 0) a).2

end

/-- Concavity survives removal of the Gaussian projection. -/
public theorem translated_survival_concave {n : ℕ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) (c R : ℝ)
    (q : (Fin n → Plane) → ℝ) (hq : Measurable q)
    (hqc : ConcaveOn ℝ univ q)
    (hshift : ∀ a b u α β, α + β = 1 →
      q (α • a + β • b + u) - q (α • a + β • b) =
        α * (q (a + u) - q a) + β * (q (b + u) - q b))
    (hq1 : ∫⁻ a, ENNReal.ofReal (Real.exp (q a)) = 1)
    (f : (Fin n → Plane) → NoiseSpace l) (hf : Measurable f) (hR : ∀ u, ‖f u‖ ≤ R)
    (hpos : ∀ z, 0 < (translatedSurvival P ξ (fun a => ENNReal.ofReal (Real.exp (q a))) c f z).toReal) :
    ConcaveOn ℝ univ (fun z => Real.log
      (translatedSurvival P ξ (fun a => ENNReal.ofReal (Real.exp (q a))) c f z).toReal) := by
  let Q := fun a => ENNReal.ofReal (Real.exp (q a))
  let f' := fun j u => (testSpan l j).starProjection (f u)
  have hc (j : ℕ) : ConcaveOn ℝ univ (fun z =>
      Real.log (translatedSurvival P ξ Q c (f' j) z).toReal) :=
    projected_survival_concave hξ (testSpan l j) (stdOrthonormalBasis ℝ (testSpan l j)) c R q hq hqc
      hshift hq1 f hf hR
  have ht (z : ℝ) : Tendsto (fun j => Real.log (translatedSurvival P ξ Q c (f' j) z).toReal) atTop
      (𝓝 (Real.log (translatedSurvival P ξ Q c f z).toReal)) := by
    have hh := translatedSurvival_tendsto hξ (ENNReal.measurable_ofReal.comp hq.exp)
      (g := f) (f := f') (fun j => (testSpan l j).starProjection.continuous.measurable.comp hf)
      hf c z R (fun j u => ((testSpan l j).norm_starProjection_apply_le _).trans (hR u)) hR
      (fun u => testSpan_tendsto l (f u)) hq1
    exact (Real.continuousAt_log (hpos z).ne').tendsto.comp hh
  refine ⟨convex_univ, fun z₀ _ z₁ _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto ((ht z₀).const_mul a |>.add ((ht z₁).const_mul b))
    (ht (a • z₀ + b • z₁)) (Eventually.of_forall fun j => (hc j).2 (mem_univ _) (mem_univ _) ha hb hab)

end

end KPZ.TailsHeight
