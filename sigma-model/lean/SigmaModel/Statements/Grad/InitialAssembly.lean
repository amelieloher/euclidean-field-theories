module

public import SigmaModel.Statements.Grad.Initial
public import SigmaModel.Statements.Grad.Metric
public import SigmaModel.Statements.Grad.Assembly
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Statements.Hist.OmissionAssembly
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Assembly of l.grad.initial: the variance loss (P2:L3606–3657)
`GradInitialVariance` follows from `GradInitialRemoval` and the history statements of
Section 4, all named hypotheses. This file also has the law identities and integration
lemmas used for the gradient estimate in `InitialGradientAssembly`.
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist
open scoped ContDiff ENNReal

namespace SigmaModel

noncomputable section

section Common

variable {R n : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
  (h : StepData (Site R R) Empty (Site R R) (InitialLabel R) n)

/-- The conditional law of the histories above an output spin, with the spin retained. -/
def gradInitialKernel (q : Config (Site R R) n) :
    Measure (State (Site R R) Empty n × h.Collection) :=
  (h.weights ∅).joint (spinState q)

/-- The data used by both parts, at a fixed step. -/
structure GradInitialFacts : Prop where
  undo : Measurable (Function.uncurry (h.weights ∅).undo)
  kernel : Measurable (gradInitialKernel h)
  prob : ∀ q : Config (Site R R) n, IsProbabilityMeasure (h.π ∅ (spinState q))

omit [NeZero R] [LinearOrder (InitialLabel R)] in
theorem gradSpinState_measurable :
    Measurable (fun q : Config (Site R R) n => spinState q) :=
  measurable_id.prodMk measurable_const

theorem gradInitialFacts (norm : HistoryNormalisation.Stmt) (hn : 3 ≤ n) (hR : 3 ≤ R)
    {C c₀ cPath : ℝ} {P : ℕ} (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcP : 0 < cPath)
    (rp : RuleProperties h C P c₀ cPath) (rs : RuleSmooth h C P) (hch : h.chart = Set.univ) :
    GradInitialFacts h := by
  obtain ⟨hfin,-,hw,hu,-,hr⟩ := norm n hn C P c₀ cPath hC hc₀ hcP R hR _ _ _ h rp rs ∅
    MeasurableSet.empty
  have hmem : ∀ q : Config (Site R R) n, spinState q ∈ h.chart := fun q => by
    rw [hch]; trivial
  refine ⟨hu,?_,fun q => (hr _ (hmem q)).2.2.1⟩
  have hsp := gradSpinState_measurable (R := R) (n := n)
  have hw' : Measurable (fun z : Config (Site R R) n × h.Collection =>
      (h.weights ∅).weight (spinState z.1) z.2) :=
    hw.comp ((hsp.comp measurable_fst).prodMk measurable_snd)
  have hZ : Measurable (fun q : Config (Site R R) n => (h.weights ∅).Z (spinState q)) :=
    (hw'.stronglyMeasurable.integral_prod_right' (ν := (h.weights ∅).reference)).measurable
  have hd : Measurable (fun z : Config (Site R R) n × h.Collection =>
      ENNReal.ofReal ((h.weights ∅).weight (spinState z.1) z.2 /
        (h.weights ∅).Z (spinState z.1))) :=
    (hw'.div (hZ.comp measurable_fst)).ennreal_ofReal
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have he : (fun q => gradInitialKernel h q A) = fun q =>
      ∫⁻ γ, A.indicator 1 (spinState q,γ) * ENNReal.ofReal ((h.weights ∅).weight (spinState q) γ /
        (h.weights ∅).Z (spinState q)) ∂(h.weights ∅).reference := by
    funext q
    have hsl : MeasurableSet (Prod.mk (spinState q) ⁻¹' A : Set h.Collection) :=
      measurable_prodMk_left hA
    unfold gradInitialKernel HistoryWeights.joint HistoryWeights.law
    rw [Measure.map_apply measurable_prodMk_left hA, withDensity_apply _ hsl,
      ← lintegral_indicator hsl]
    refine lintegral_congr fun γ => ?_
    by_cases hγ : (spinState q,γ) ∈ A
    · rw [Set.indicator_of_mem (s := Prod.mk (spinState q) ⁻¹' A) hγ,
        Set.indicator_of_mem hγ]
      simp
    · rw [Set.indicator_of_notMem (s := Prod.mk (spinState q) ⁻¹' A) hγ,
        Set.indicator_of_notMem hγ]
      simp
  rw [he]
  refine Measurable.lintegral_prod_right' (f := fun z : Config (Site R R) n × h.Collection =>
    A.indicator 1 (spinState z.1,z.2) * ENNReal.ofReal ((h.weights ∅).weight (spinState z.1) z.2 /
      (h.weights ∅).Z (spinState z.1))) ?_
  exact ((measurable_one.indicator hA).comp
    ((hsp.comp measurable_fst).prodMk measurable_snd)).mul hd

variable {h}

/-- The restored fine spin as a function of the output spin and the history. -/
theorem gradUndo_measurable (F : GradInitialFacts h) :
    Measurable (fun z : Config (Site R R) n × h.Collection =>
      (Collection.undo z.2 (spinState z.1)).1) :=
  F.undo.comp ((gradSpinState_measurable.comp measurable_fst).prodMk measurable_snd)

theorem gradUndo_measurable_right (F : GradInitialFacts h) (q : Config (Site R R) n) :
    Measurable (fun γ : h.Collection => (Collection.undo γ (spinState q)).1) :=
  (gradUndo_measurable F).comp measurable_prodMk_left

/-- Integration of a function of the fine spin over a mixture of the conditional laws. -/
theorem gradLintegral_restored (F : GradInitialFacts h) (ν : Measure (Config (Site R R) n))
    (g : Config (Site R R) n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g x ∂h.restoredFine (ν.bind (gradInitialKernel h))) =
      ∫⁻ q, ∫⁻ γ, g (Collection.undo γ (spinState q)).1 ∂h.π ∅ (spinState q) ∂ν := by
  have hu : Measurable (fun z : State (Site R R) Empty n × h.Collection =>
      (Collection.undo z.2 z.1).1) := F.undo
  unfold StepData.restoredFine
  rw [lintegral_map hg hu]
  refine (Measure.lintegral_bind F.kernel.aemeasurable (hg.comp hu).aemeasurable).trans ?_
  refine lintegral_congr fun q => ?_
  unfold gradInitialKernel HistoryWeights.joint
  rw [lintegral_map (hg.comp hu) measurable_prodMk_left]
  rfl

/-- The total mass of the output law is that of the restored law. -/
theorem gradRestored_univ (F : GradInitialFacts h) (ν : Measure (Config (Site R R) n)) :
    h.restoredFine (ν.bind (gradInitialKernel h)) Set.univ = ν Set.univ := by
  have h1 := gradLintegral_restored F ν (fun _ => 1) measurable_const
  have h2 : ∀ q : Config (Site R R) n,
      (∫⁻ _ : h.Collection, (1 : ℝ≥0∞) ∂h.π ∅ (spinState q)) = 1 := by
    intro q
    have := F.prob q
    rw [lintegral_one, measure_univ]
  simp only [h2, lintegral_one] at h1
  exact h1

/-- The same identity for a bounded measurable nonnegative real function. -/
theorem gradIntegral_restored (F : GradInitialFacts h) (ν : Measure (Config (Site R R) n))
    [IsFiniteMeasure ν] (g : Config (Site R R) n → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    {M : ℝ} (hM : ∀ x, g x ≤ M) :
    Integrable (fun q => ∫ γ, g (Collection.undo γ (spinState q)).1 ∂h.π ∅ (spinState q)) ν ∧
    (∫ q, ∫ γ, g (Collection.undo γ (spinState q)).1 ∂h.π ∅ (spinState q) ∂ν) =
      ∫ x, g x ∂h.restoredFine (ν.bind (gradInitialKernel h)) := by
  have hb : ∀ x, ‖g x‖ ≤ M := fun x => by
    rw [Real.norm_of_nonneg (hg0 x)]; exact hM x
  have hin : ∀ q, Integrable (fun γ => g (Collection.undo γ (spinState q)).1)
      (h.π ∅ (spinState q)) := by
    intro q
    have := F.prob q
    exact Integrable.of_bound (hg.comp (gradUndo_measurable_right F q)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun γ => hb _)
  let G := fun q => ∫ γ, g (Collection.undo γ (spinState q)).1 ∂h.π ∅ (spinState q)
  have hfin : IsFiniteMeasure (h.restoredFine (ν.bind (gradInitialKernel h))) :=
    ⟨by rw [gradRestored_univ F]; exact measure_lt_top _ _⟩
  have hmeas : Measurable G := by
    have he : G = fun q => (∫⁻ γ, ENNReal.ofReal (g (Collection.undo γ (spinState q)).1)
        ∂h.π ∅ (spinState q)).toReal := by
      funext q
      exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => hg0 _)
        (hin q).aestronglyMeasurable
    rw [he]
    refine Measurable.ennreal_toReal ?_
    have hm : Measurable (fun z : State (Site R R) Empty n × h.Collection =>
        ENNReal.ofReal (g (Collection.undo z.2 z.1).1)) := (hg.comp F.undo).ennreal_ofReal
    have he2 : (fun q => ∫⁻ γ, ENNReal.ofReal (g (Collection.undo γ (spinState q)).1)
        ∂h.π ∅ (spinState q)) = fun q => ∫⁻ z, ENNReal.ofReal (g (Collection.undo z.2 z.1).1)
          ∂gradInitialKernel h q := by
      funext q
      unfold gradInitialKernel HistoryWeights.joint
      rw [lintegral_map hm measurable_prodMk_left]
      rfl
    rw [he2]
    exact (Measure.measurable_lintegral hm).comp F.kernel
  have hG0 : ∀ q, 0 ≤ G q := fun q => integral_nonneg fun _ => hg0 _
  have hGM : ∀ q, ‖G q‖ ≤ M := by
    intro q
    have := F.prob q
    refine (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun γ => hb _)).trans_eq ?_
    rw [probReal_univ, mul_one]
  have hGi : Integrable G ν :=
    Integrable.of_bound hmeas.aestronglyMeasurable M (Filter.Eventually.of_forall hGM)
  refine ⟨hGi,?_⟩
  change ∫ q, G q ∂ν = _
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hG0)
      hmeas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0) hg.aestronglyMeasurable,
    gradLintegral_restored F ν _ hg.ennreal_ofReal]
  congr 1
  refine lintegral_congr fun q => ?_
  exact ofReal_integral_eq_lintegral_ofReal (hin q) (Filter.Eventually.of_forall fun _ => hg0 _)

end Common

/-- A test smooth on the whole sphere product is continuous. -/
theorem gradContinuous_of_smooth {X : Type*} [Fintype X] {n : ℕ} {f : Config X n → ℂ}
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ)) : Continuous f := by
  have hu : ∀ q : Config X n, Bg.ambientConfig q ∈ ambientChart (Set.univ : Set (Config X n)) := by
    intro q
    refine ⟨fun x h => ?_,trivial⟩
    have h1 : ‖(q x : Amb n)‖ = 1 := by simp
    rw [show (q x : Amb n) = 0 from h, norm_zero] at h1
    exact zero_ne_one h1
  have he : f = normalizedExtension f ∘ Bg.ambientConfig := by
    funext q
    have h0 : ∀ x, Bg.ambientConfig q x ≠ 0 := (hu q).1
    simp only [Function.comp, normalizedExtension, dite_eq_left h0]
    congr 1
    funext x
    apply Subtype.ext
    have h1 : ‖(q x : Amb n)‖ = 1 := by simp
    change (q x : Amb n) = hat (q x : Amb n)
    rw [hat, h1, inv_one, one_smul]
  have hc : Continuous (Bg.ambientConfig : Config X n → X → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  rw [he]
  exact hf.continuousOn.comp_continuous hc hu

theorem gradRemoval_none_le {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) (Rc : Option (Site R R) → Config (Site R R) n → ℝ)
    (h0 : ∀ o q, 0 ≤ Rc o q) : ∫ q, Rc none q ∂compactLaw t b U ≤ removalCost t b U Rc := by
  unfold removalCost
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun o _ => ?_)
  refine Real.sSup_nonneg ?_
  rintro _ ⟨D,rfl⟩
  exact integral_nonneg (h0 _)

theorem gradInitialRemoval_nonneg {R n : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
    (h : StepData (Site R R) Empty (Site R R) (InitialLabel R) n) (u₀ : ℝ)
    (o : Option (Site R R)) (f : Config (Site R R) n → ℂ) (q : Config (Site R R) n) :
    0 ≤ initialRemoval h u₀ o f q :=
  gradHistoryRemoval_nonneg h u₀ o f (spinState q)

theorem gradInitialVariance_of (ker : HistoryInitialKernel.Stmt)
    (joint : HistoryJointLaw.Stmt) (norm : HistoryNormalisation.Stmt)
    (ex : HistoryInverseExists.Stmt) (en : HistoryInverseEnergy.Stmt)
    (rem : GradInitialRemoval.Stmt) : GradInitialVariance.Stmt := by
  intro n hn tests hres C α c₀ cPath u₀ hC hα hc₀ hcP hu huα P sStar
  obtain ⟨B,b₁,hB,hb₁,rem⟩ := rem n hn tests hres C α c₀ cPath u₀ hC hα hc₀ hcP hu huα P sStar
  obtain ⟨b₂,hb₂,ex⟩ := ex n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨b₃,hb₃,en⟩ := en n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  refine ⟨2*B,max b₁ (max b₂ b₃),by positivity,hb₁.trans (le_max_left _ _),?_⟩
  intro R hR _ _ h hb hin f hf U Rcost loss
  obtain ⟨hguard,hstep,rp,rs,hinc,-⟩ := id hin
  have hb1 : b₁ ≤ h.b := (le_max_left _ _).trans hb
  have hb2 : b₂ ≤ h.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb3 : b₃ ≤ h.b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hch : h.chart = Set.univ := hstep.2.2.1
  have F := gradInitialFacts h norm hn hR hC hc₀ hcP rp rs hch
  obtain ⟨-,hcost,-⟩ := rem R hR h hb1 hin f hf
  obtain ⟨hin1,-,-,hbind,-⟩ := ker n hn tests C P c₀ cPath hC hc₀ hcP R hR hguard h rp rs hstep
  obtain ⟨-,-,hundo,-⟩ := joint n hn C P c₀ cPath hC hc₀ hcP R hR _ _ _ h rp rs
  set μ := compactLaw tests h.b U with hμ
  have hbind' : h.jointLaw = μ.bind (gradInitialKernel h) := hbind
  have htorus : h.restoredFine (μ.bind (gradInitialKernel h)) = torusLaw h.b R R n := by
    rw [← hbind', ← hin1]
    unfold StepData.restoredFine
    rw [← hundo, Measure.map_map measurable_fst
      (show Measurable (fun z : State (Site R R) Empty n × h.Collection =>
        Collection.undo z.2 z.1) from ?_)]
    · rfl
    · exact Measurable.prodMk F.undo (measurable_const' fun _ _ => Subsingleton.elim _ _)
  have htfin : IsFiniteMeasure (torusLaw h.b R R n) := by
    refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    unfold torusLaw normalize
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  have hμfin : IsFiniteMeasure μ :=
    ⟨by rw [← gradRestored_univ F μ, htorus]; exact measure_lt_top _ _⟩
  have hfc : Continuous f := gradContinuous_of_smooth hf
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hfc.continuousOn
  have hM' : ∀ x, ‖f x‖ ≤ M := fun x => hM x trivial
  let Fq := initialTest h f
  let X := fun (q : Config (Site R R) n) (γ : h.Collection) =>
    (Collection.undo γ (spinState q)).1
  have hXm : ∀ q, Measurable (fun γ => f (X q γ)) := fun q =>
    hfc.measurable.comp (gradUndo_measurable_right F q)
  have hfi : ∀ q, Integrable (fun γ => f (X q γ)) (h.π ∅ (spinState q)) := fun q => by
    have := F.prob q
    exact Integrable.of_bound (hXm q).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun γ => hM' _)
  have hfμ : Integrable f (torusLaw h.b R R n) :=
    Integrable.of_bound hfc.aestronglyMeasurable M (Filter.Eventually.of_forall hM')
  have hFm : Measurable Fq := by
    have he : Fq = fun q => ∫ γ, f (X q γ) ∂h.π ∅ (spinState q) := rfl
    have hm : StronglyMeasurable (fun z : State (Site R R) Empty n × h.Collection =>
        f (Collection.undo z.2 z.1).1) := (hfc.measurable.comp F.undo).stronglyMeasurable
    have he2 : Fq = fun q => ∫ z, f (Collection.undo z.2 z.1).1 ∂gradInitialKernel h q := by
      rw [he]
      funext q
      unfold gradInitialKernel HistoryWeights.joint
      rw [integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable]
      rfl
    rw [he2]
    exact (MeasureTheory.StronglyMeasurable.integral_kernel
      (κ := ⟨gradInitialKernel h,F.kernel⟩) hm).measurable
  have hFb : ∀ q, ‖Fq q‖ ≤ M := by
    intro q
    have := F.prob q
    refine (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun γ => hM' (X q γ))).trans_eq ?_
    rw [probReal_univ, mul_one]
  have hFi : Integrable Fq μ :=
    Integrable.of_bound hFm.aestronglyMeasurable M (Filter.Eventually.of_forall hFb)
  -- the mean
  have hmean : (∫ x, f x ∂torusLaw h.b R R n) = ∫ q, Fq q ∂μ := by
    have key : ∀ g : Config (Site R R) n → ℝ, Measurable g → (∀ x, ‖g x‖ ≤ M) →
        (∫ x, g x ∂torusLaw h.b R R n) = ∫ q, ∫ γ, g (X q γ) ∂h.π ∅ (spinState q) ∂μ := by
      intro g hg hgM
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hgM (fun _ =>
        ⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by simp⟩))
      have h1 := gradIntegral_restored F μ (fun x => g x + M) (hg.add_const M)
        (fun x => by
          have := (abs_le.mp (hgM x)).1
          linarith)
        (M := 2*M) (fun x => by
          have := (abs_le.mp (hgM x)).2
          linarith)
      rw [htorus] at h1
      have hgi : Integrable g (torusLaw h.b R R n) :=
        Integrable.of_bound hg.aestronglyMeasurable M (Filter.Eventually.of_forall hgM)
      have hgq : ∀ q, Integrable (fun γ => g (X q γ)) (h.π ∅ (spinState q)) := fun q => by
        have := F.prob q
        exact Integrable.of_bound
          (hg.comp (gradUndo_measurable_right F q)).aestronglyMeasurable M
          (Filter.Eventually.of_forall fun γ => hgM _)
      have h2 : (fun q => ∫ γ, (g (X q γ) + M) ∂h.π ∅ (spinState q)) =
          fun q => (∫ γ, g (X q γ) ∂h.π ∅ (spinState q)) + M := by
        funext q
        have := F.prob q
        rw [integral_add (hgq q) (integrable_const M), integral_const, probReal_univ, one_smul]
      have h3 : Integrable (fun q => ∫ γ, g (X q γ) ∂h.π ∅ (spinState q)) μ := by
        have h4 : Integrable (fun q => ∫ γ, (g (X q γ) + M) ∂h.π ∅ (spinState q)) μ := h1.1
        rw [h2] at h4
        refine (h4.sub (integrable_const M)).congr (Filter.Eventually.of_forall fun q => ?_)
        simp
      have h5 : (∫ q, ∫ γ, (g (X q γ) + M) ∂h.π ∅ (spinState q) ∂μ) =
          ∫ x, (g x + M) ∂torusLaw h.b R R n := h1.2
      rw [h2, integral_add h3 (integrable_const M), integral_add hgi (integrable_const M)] at h5
      have h6 : μ.real Set.univ = (torusLaw h.b R R n).real Set.univ := by
        unfold Measure.real
        rw [← htorus, gradRestored_univ F]
      rw [integral_const, integral_const, h6] at h5
      exact (add_right_cancel h5).symm
    have hre := key (fun x => (f x).re) (Complex.measurable_re.comp hfc.measurable)
      (fun x => (Complex.abs_re_le_norm _).trans (hM' x))
    have him := key (fun x => (f x).im) (Complex.measurable_im.comp hfc.measurable)
      (fun x => (Complex.abs_im_le_norm _).trans (hM' x))
    apply Complex.ext
    · refine ((integral_re hfμ).symm.trans (hre.trans ?_)).trans (integral_re hFi)
      exact integral_congr_ae (Filter.Eventually.of_forall fun q => integral_re (hfi q))
    · refine ((integral_im hfμ).symm.trans (him.trans ?_)).trans (integral_im hFi)
      exact integral_congr_ae (Filter.Eventually.of_forall fun q => integral_im (hfi q))
  set m := ∫ q, Fq q ∂μ with hm
  -- the conditional variance
  let Vq := fun q => ∫ γ, ‖f (X q γ) - Fq q‖^2 ∂h.π ∅ (spinState q)
  have hpyth : ∀ q, (∫ γ, ‖f (X q γ) - m‖^2 ∂h.π ∅ (spinState q)) = Vq q + ‖Fq q - m‖^2 := by
    intro q
    have := F.prob q
    have h1 : Integrable (fun γ => f (X q γ) - Fq q) (h.π ∅ (spinState q)) :=
      (hfi q).sub (integrable_const _)
    have h2 : Integrable (fun γ => ‖f (X q γ) - Fq q‖^2) (h.π ∅ (spinState q)) := by
      refine Integrable.of_bound (((hXm q).sub_const _).norm.pow_const 2).aestronglyMeasurable
        ((2*M)^2) (Filter.Eventually.of_forall fun γ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have : ‖f (X q γ) - Fq q‖ ≤ 2*M := (norm_sub_le _ _).trans
        ((add_le_add (hM' _) (hFb q)).trans_eq (by ring))
      gcongr
    have h3 : ∀ γ, ‖f (X q γ) - m‖^2 = ‖f (X q γ) - Fq q‖^2 +
        (2 * inner ℝ (Fq q - m) (f (X q γ) - Fq q) + ‖Fq q - m‖^2) := by
      intro γ
      have h4 := norm_add_sq_real (f (X q γ) - Fq q) (Fq q - m)
      rw [sub_add_sub_cancel] at h4
      rw [h4, real_inner_comm]
      ring
    have h5 : Integrable (fun γ => 2 * inner ℝ (Fq q - m) (f (X q γ) - Fq q))
        (h.π ∅ (spinState q)) := (h1.const_inner _).const_mul 2
    have h6 : (∫ γ, (f (X q γ) - Fq q) ∂h.π ∅ (spinState q)) = 0 := by
      rw [integral_sub (hfi q) (integrable_const _), integral_const, probReal_univ, one_smul]
      exact sub_self _
    have h7 : Integrable (fun γ => 2 * inner ℝ (Fq q - m) (f (X q γ) - Fq q) + ‖Fq q - m‖^2)
        (h.π ∅ (spinState q)) := h5.add (integrable_const _)
    simp only [h3]
    rw [integral_add h2 h7,
      integral_add h5 (integrable_const _), integral_const_mul, integral_inner h1, h6,
      inner_zero_right, integral_const, probReal_univ, one_smul]
    simp [Vq]
  have hbnd : ∀ x, ‖f x - m‖^2 ≤ (M + ‖m‖)^2 := fun x => by
    have : ‖f x - m‖ ≤ M + ‖m‖ := (norm_sub_le _ _).trans (add_le_add (hM' x) le_rfl)
    gcongr
  have hgm : Measurable (fun x => ‖f x - m‖^2) := (hfc.measurable.sub_const m).norm.pow_const 2
  have htot := gradIntegral_restored F μ (fun x => ‖f x - m‖^2) hgm (fun x => sq_nonneg _) hbnd
  rw [htorus] at htot
  have hFm2 : Integrable (fun q => ‖Fq q - m‖^2) μ := by
    refine Integrable.of_bound ((hFm.sub_const m).norm.pow_const 2).aestronglyMeasurable
      ((M+‖m‖)^2) (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have : ‖Fq q - m‖ ≤ M + ‖m‖ := (norm_sub_le _ _).trans (add_le_add (hFb q) le_rfl)
    gcongr
  have hVi : Integrable Vq μ := by
    have h1 : Integrable (fun q => Vq q + ‖Fq q - m‖^2) μ :=
      htot.1.congr (Filter.Eventually.of_forall hpyth)
    refine (h1.sub hFm2).congr (Filter.Eventually.of_forall fun q => ?_)
    simp
  have hloss : loss = ∫ q, Vq q ∂μ := by
    have h1 : varL2 (torusLaw h.b R R n) f = ∫ q, (Vq q + ‖Fq q - m‖^2) ∂μ := by
      unfold varL2
      rw [hmean, ← htot.2]
      exact integral_congr_ae (Filter.Eventually.of_forall hpyth)
    have h2 : varL2 μ Fq = ∫ q, ‖Fq q - m‖^2 ∂μ := rfl
    change varL2 (torusLaw h.b R R n) f - varL2 μ Fq = _
    rw [h1, h2, integral_add hVi hFm2]
    ring
  -- the energy inequality at each output spin
  have hV : ∀ q, Vq q ≤ 2 * Rcost none q := by
    intro q
    have hmem : spinState q ∈ h.chart := by rw [hch]; trivial
    have htest : Measurable (fun γ => historyTest h f (spinState q) γ) := hXm q
    have hbdd : boundedTest (fun γ => historyTest h f (spinState q) γ) :=
      ⟨M,(norm_nonneg _).trans (hM' (X q empty)),fun γ => hM' _⟩
    obtain ⟨-,hex⟩ := ex R hR _ _ _ h hb2 rp rs hinc ∅ MeasurableSet.empty
    obtain ⟨G,-,hG⟩ := hex (fun z => historyTest h f z.1 z.2) (hfc.measurable.comp F.undo)
      ⟨M,(norm_nonneg _).trans (hM' (X q empty)),fun z => hM' _⟩
    exact (en R hR _ _ _ h hb3 rp rs hinc ∅ MeasurableSet.empty (spinState q) hmem
      _ (fun γ => G (spinState q,γ)) htest hbdd (hG _ hmem)).2
  have hμrem := (rem R hR h hb1 hin f hf).1.1
  have h2 : ∫ q, Vq q ∂μ ≤ 2 * removalCost tests h.b U Rcost := by
    refine (integral_mono hVi (hμrem.const_mul 2) hV).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (gradRemoval_none_le _ _ _ _ fun o q =>
      gradInitialRemoval_nonneg h u₀ o f q) (by norm_num)
  rw [hloss]
  refine ⟨integral_nonneg fun q => integral_nonneg fun _ => sq_nonneg _,h2,?_⟩
  refine (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end
end SigmaModel
