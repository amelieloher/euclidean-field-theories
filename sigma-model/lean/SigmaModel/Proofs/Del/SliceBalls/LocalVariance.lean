module

public import SigmaModel.Proofs.Del.SliceBalls.BallArea
import SigmaModel.Proofs.Prob.BallPoincare.Proof
import SigmaModel.Proofs.Bg.Sphere.Calculus.SphereCalculus
import SigmaModel.Proofs.Grad.ProjectionVariance.Basic

/-! The local gradient estimate for `DelSliceBalls`, P2:L3933–3937. -/

@[expose] public section

namespace SigmaModel.DelSliceBalls

open Compact Del Grad Hist MeasureTheory ProbabilityTheory Metric Set Bg
open scoped ENNReal

noncomputable section

variable {R : ℕ}

private def extendLinear (P : Finset (Site R R)) : (P → Amb 3) →L[ℝ] Site R R → Amb 3 :=
  ContinuousLinearMap.pi fun x =>
    if hx : x ∈ P then ContinuousLinearMap.proj (⟨x, hx⟩ : P) else 0

private def extendAmbient (P : Finset (Site R R)) (e : Spins R 3) (a : P → Amb 3) :
    Site R R → Amb 3 := extendLinear P a + fun x => if x ∈ P then 0 else (e x : Amb 3)

private theorem extendAmbient_spin (P : Finset (Site R R)) (e : Spins R 3) (q : Config P 3) :
    extendAmbient P e (ambientConfig q) = ambientConfig (attach P e q) := by
  funext x
  by_cases hx : x ∈ P <;> simp [extendAmbient, extendLinear, ambientConfig, attach, hx]

private theorem extendLinear_single (P : Finset (Site R R)) (i : P) (v : Amb 3) :
    extendLinear P (Pi.single i v) = Pi.single i.val v := by
  funext x
  by_cases hx : x ∈ P
  · by_cases hi : x = i.val
    · subst x
      simp [extendLinear, i.property]
    · have hi' : (⟨x, hx⟩ : P) ≠ i := fun he => hi (congrArg Subtype.val he)
      simp [extendLinear, hx, hi, hi', Pi.single_eq_of_ne]
  · have hi : x ≠ i.val := fun he => hx (he ▸ i.property)
    simp [extendLinear, hx, hi, Pi.single_eq_of_ne]

variable [NeZero R]

private theorem extendAmbient_deriv (P : Finset (Site R R)) (e : Spins R 3) (a : P → Amb 3) :
    HasFDerivAt (extendAmbient P e) (extendLinear P) a :=
  (extendLinear P).hasFDerivAt.add_const (fun x => if x ∈ P then 0 else (e x : Amb 3))

private theorem pullback_rotation_energy {τ : ℝ} {P : Finset (Site R R)}
    {f : Spins R 3 → ℝ} {q : Config P 3} {e : Spins R 3}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart τ)))
    (hq : attach P e q ∈ chart τ) :
    ∑ i, ∑ p : RotPlane 3, |rotDeriv i (planeGenerator p)
        (normalizedExtension f ∘ extendAmbient P e) (ambientConfig q)| ^ 2 =
      ∑ x ∈ P, siteDerivativeSq f (attach P e q) x := by
  have ho := CompactLocalCentres.isOpen_ambientChart _
    (CompactLaws.isOpen_chart (R := R) (n := 3) τ)
  have hm := CompactLocalCentres.ambientChart_coe (chart τ) _ hq
  have hdiff := (hf.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)
  have hd :
      fderiv ℝ (normalizedExtension f ∘ extendAmbient P e) (ambientConfig q) =
        (derivative f (attach P e q)).comp (extendLinear P) := by
    have h := (extendAmbient_deriv P e (ambientConfig q))
    have hh : DifferentiableAt ℝ (normalizedExtension f) (extendAmbient P e (ambientConfig q)) :=
      (extendAmbient_spin P e q).symm ▸ hdiff
    rw [fderiv_comp _ hh h.differentiableAt, h.fderiv, extendAmbient_spin]
    rfl
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro i _
  let L := (derivative f (attach P e q)).comp
    (ContinuousLinearMap.single ℝ (fun _ : Site R R => Amb 3) i.val)
  have he := (SphereCalculus.proof 3 (q i)).2 L
  unfold rotDeriv siteGenerator siteDerivativeSq
  simp only [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    ContinuousLinearMap.proj_apply, extendLinear_single]
  simpa [L, Real.norm_eq_abs, sq_abs, ambientConfig] using he

private theorem local_real_variance (N : ℕ) {r : ℝ} (hr : 0 < r)
    {C : ℝ}
    (hC : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ N →
      ∀ (q : Config I 3) (F : (I → Amb 3) → ℝ),
      (∀ v : Config I 3, (∀ i, dist (v i) (q i) ≤ 3 * r) →
        ContDiffAt ℝ 1 F (ambientConfig v)) →
      variance (F ∘ ambientConfig) (probProductBall q r) ≤
        C * ∫ v, (∑ i : I, ∑ p : RotPlane 3,
          |rotDeriv i (planeGenerator p) F (ambientConfig v)| ^ 2) ∂probProductBall q (3 * r))
    {P : Finset (Site R R)} {e q : Spins R 3} {τ : ℝ}
    (hP : P.card ≤ N) (hq : agreesOff P e q)
    (hchart : ∀ a, agreesOff P e a → dist a q ≤ 3 * r → a ∈ chart τ)
    {f : Spins R 3 → ℝ} (hfm : Measurable f)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart τ))) :
    variance f (ballArea P e q r) ≤
      C * ∫ v, (∑ x ∈ P, siteDerivativeSq f v x) ∂ballArea P e q (3 * r) := by
  let q₀ : Config P 3 := fun i => q i
  let F := normalizedExtension f ∘ extendAmbient P e
  have happ (a : Config P 3) (ha : dist a q₀ ≤ 3 * r) : attach P e a ∈ chart τ := by
    apply hchart _ (fun x hx => (attach_outside a hx).symm)
    rw [← attach_of_agreesOff hq, (attach_isometry P e).dist_eq]
    exact ha
  have hF (a : Config P 3) (ha : ∀ i, dist (a i) (q₀ i) ≤ 3 * r) :
      ContDiffAt ℝ 1 F (ambientConfig a) := by
    have hc := happ a ((dist_pi_le_iff (by positivity)).2 ha)
    have hm := CompactLocalCentres.ambientChart_coe (chart τ) _ hc
    have ho := CompactLocalCentres.isOpen_ambientChart _
      (CompactLaws.isOpen_chart (R := R) (n := 3) τ)
    have h₁ : ContDiffAt ℝ 1 (normalizedExtension f) (ambientConfig (attach P e a)) :=
      (hf.contDiffAt (ho.mem_nhds hm)).of_le (by simp)
    have h₂ : ContDiffAt ℝ 1 (extendAmbient P e) (ambientConfig a) :=
      ((extendLinear P).contDiff.add contDiff_const).contDiffAt
    have h₁' : ContDiffAt ℝ 1 (normalizedExtension f)
        (extendAmbient P e (ambientConfig a)) := (extendAmbient_spin P e a).symm ▸ h₁
    exact h₁'.comp _ h₂
  have hFc : F ∘ ambientConfig = f ∘ attach P e := by
    funext a
    simp only [F, Function.comp_apply, extendAmbient_spin]
    exact CompactLocalCentres.normalizedExtension_coe f _
  have hH : Measurable (fun v : Spins R 3 => ∑ x ∈ P, siteDerivativeSq f v x) := by
    apply Finset.measurable_sum
    intro x _
    unfold siteDerivativeSq derivative
    apply Finset.measurable_sum
    intro j _
    apply Measurable.pow_const _ 2
    have hamb : Measurable (ambientConfig : Spins R 3 → Site R R → Amb 3) :=
      Measurable.of_eval fun y => measurable_subtype_coe.comp (measurable_pi_apply y)
    have hD := (measurable_fderiv ℝ (normalizedExtension f)).comp hamb
    have hv : Measurable (fun v : Spins R 3 =>
        (Pi.single x (spinProj (v x : Amb 3) (EuclideanSpace.single j 1)) : Site R R → Amb 3)) := by
      apply (continuous_single x).measurable.comp
      unfold spinProj
      fun_prop
    exact isBoundedBilinearMap_apply.continuous.measurable.comp (hD.prodMk hv)
  have h := hC P (by simpa) q₀ F hF
  rw [ballArea_eq_map hq hr, ballArea_eq_map hq (show 0 < 3 * r by positivity),
    integral_map (attach_continuous P e).measurable.aemeasurable hH.aestronglyMeasurable,
    variance_map hfm.aemeasurable (attach_continuous P e).measurable.aemeasurable, ← hFc]
  refine h.trans_eq ?_
  congr 1
  apply integral_congr_ae
  have hs : ∀ᵐ v ∂probProductBall q₀ (3 * r), v ∈ ball q₀ (3 * r) := by
    unfold probProductBall normalize
    rw [show {v : Config P 3 | ∀ i, dist (v i) (q₀ i) < 3 * r} = ball q₀ (3 * r) by
      ext v; exact (dist_pi_lt_iff (by positivity)).symm]
    exact (ae_restrict_mem measurableSet_ball).filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [hs] with v hv
  exact pullback_rotation_energy hf (happ v hv.le)

/-- Variance of a complex test is the sum of the variances of its real coordinates. -/
theorem complex_centered_lintegral {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f) (hb : boundedTest f) :
    (∫⁻ x, ENNReal.ofReal (‖f x - ∫ y, f y ∂μ‖ ^ 2) ∂μ) =
      ENNReal.ofReal (variance (fun x => (f x).re) μ) +
      ENNReal.ofReal (variance (fun x => (f x).im) μ) := by
  obtain ⟨K, _, hK⟩ := hb
  have hmem : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable K (ae_of_all _ hK)
  have hi := hmem.integrable (by norm_num)
  have hre : MemLp (fun q => (f q).re) 2 μ :=
    MemLp.of_bound (Complex.continuous_re.measurable.comp hf).aestronglyMeasurable K
      (ae_of_all _ fun q => (RCLike.norm_re_le_norm (f q)).trans (hK q))
  have him : MemLp (fun q => (f q).im) 2 μ :=
    MemLp.of_bound (Complex.continuous_im.measurable.comp hf).aestronglyMeasurable K
      (ae_of_all _ fun q => (RCLike.norm_im_le_norm (f q)).trans (hK q))
  rw [ofReal_variance hre, ofReal_variance him,
    evariance_eq_lintegral_ofReal, evariance_eq_lintegral_ofReal, ← lintegral_add_left]
  · apply lintegral_congr
    intro x
    have hre' : (∫ y, f y ∂μ).re = ∫ y, (f y).re ∂μ := (integral_re hi).symm
    have him' : (∫ y, f y ∂μ).im = ∫ y, (f y).im ∂μ := (integral_im hi).symm
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      hre', him', ENNReal.ofReal_add (mul_self_nonneg _) (mul_self_nonneg _)]
    simp [pow_two]
  · fun_prop

private theorem ofReal_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hf : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ h)).le
  · simp [integral_undef hf]

/-- Centred complex variance on a fibre ball is controlled by the gradient on its enlargement. -/
theorem local_variance (N : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1 / 10) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (P : Finset (Site R R)), P.card ≤ N →
      ∀ (e q : Spins R 3) (τ : ℝ), agreesOff P e q →
      (∀ a, agreesOff P e a → dist a q ≤ 3 * r → a ∈ chart τ) →
      ∀ f : Spins R 3 → ℂ, Measurable f → boundedTest f →
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart τ)) →
      (∫⁻ a, ENNReal.ofReal (‖f a - ∫ y, f y ∂ballArea P e q r‖ ^ 2)
          ∂ballArea P e q r) ≤
        ENNReal.ofReal (2 * C) *
          ∫⁻ a, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f a x) ∂ballArea P e q (3 * r) := by
  obtain ⟨C, hC, h⟩ := ProbProductBallPoincare.proof N r hr hr₁
  refine ⟨C, hC, fun R _ P hP e q τ hq hchart f hfm hfb hf => ?_⟩
  have := ballArea_probability hq hr
  rw [complex_centered_lintegral hfm hfb]
  let G := ∫⁻ a, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f a x) ∂ballArea P e q (3 * r)
  have hpart (A : ℂ →L[ℝ] ℝ) (hA : ∀ a x,
      siteDerivativeSq (fun v => A (f v)) a x ≤ complexSiteSq f a x) :
      ENNReal.ofReal (variance (fun a => A (f a)) (ballArea P e q r)) ≤ ENNReal.ofReal C * G := by
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun a => A (f a)))
        (ambientChart (chart τ)) := by
      refine (A.contDiff.comp_contDiffOn hf).congr fun v hv => ?_
      obtain ⟨hn, _⟩ := hv
      simp only [Function.comp_apply, normalizedExtension, dite_eq_left hn]
    have hv := local_real_variance N hr (fun I _ _ hI c F hF => (h I hI c F hF).2.2)
      hP hq hchart (A.continuous.measurable.comp hfm) hs
    refine (ENNReal.ofReal_le_ofReal hv).trans ?_
    rw [ENNReal.ofReal_mul hC.le]
    apply mul_le_mul_right
    refine (ofReal_integral_le fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).trans ?_
    exact lintegral_mono fun a => ENNReal.ofReal_le_ofReal
      (Finset.sum_le_sum fun x _ => hA a x)
  have hRe := hpart Complex.reCLM (fun _ _ => le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hIm := hpart Complex.imCLM (fun _ _ => le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine (add_le_add hRe hIm).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add hC.le hC.le, two_mul]

end

end SigmaModel.DelSliceBalls


