module

public import SigmaModel.Proofs.Hist.ObservationKernel.Tools
public import SigmaModel.Proofs.Compact.FactorGuards.MeasurableExtension
public import SigmaModel.Proofs.Compact.Truncation.Smoothness
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Statements.Compact.Tests

/-!
# The retained reverse law of an observation step (P2:L1811–1815, L1876–1878)

For `HistoryObservationKernel`: the integral of the reverse law as an iterated integral of the
regular integrand and the history density, its marginal in the coarse spin, and measurability
in the coarse spin on the chart.
-/

public section

open MeasureTheory SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel.HistoryObservationKernel

open CompactLaws FactorGuards

variable {n : ℕ} {g : Grid} {Γ : Type*} [MeasurableSpace Γ] (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
  (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
  (h : HistoryWeights (Config g.X n × Config g.Y n) Γ (Config g.X n))
  [SFinite h.reference] (hw : Measurable (Function.uncurry h.weight))

include hw

/-- The reverse integral is the iterated integral against the regular density. -/
theorem lintegral_reverseJoint (V : Config g.Y n)
    (hi : IntegrableOn (fun q => g.regularIntegrand φ t b U S h.Z q V) (chart t.τ)
      (productUnif g.X n))
    {F : (Config g.X n × Config g.Y n) × Γ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂g.reverseJoint φ t b U S h V =
      ∫⁻ q in chart t.τ,
        ENNReal.ofReal (g.regularIntegrand φ t b U S h.Z q V /
          g.regularFactor φ t b U S h.Z V) * ∫⁻ z, F z ∂h.joint (q, V)
        ∂productUnif g.X n := by
  have hκ : Measurable (fun q => h.joint (q, V)) :=
    (measurable_joint h hw).comp measurable_prodMk_right
  have hd : AEMeasurable (fun q => ENNReal.ofReal (g.regularIntegrand φ t b U S h.Z q V /
      g.regularFactor φ t b U S h.Z V)) ((productUnif g.X n).restrict (chart t.τ)) :=
    (hi.aemeasurable.div_const _).ennreal_ofReal
  have hF' : Measurable (fun q => ∫⁻ z, F z ∂h.joint (q, V)) :=
    (Measure.measurable_lintegral hF).comp hκ
  rw [Grid.reverseJoint, Measure.lintegral_bind hκ.aemeasurable hF.aemeasurable,
    Grid.conditionalFine, lintegral_withDensity_eq_lintegral_mul₀ hd hF'.aemeasurable]
  rfl

/-- The coarse spin of the reverse draw is the given one. -/
theorem reverseJoint_snd (V : Config g.Y n)
    (hi : IntegrableOn (fun q => g.regularIntegrand φ t b U S h.Z q V) (chart t.τ)
      (productUnif g.X n))
    (hprob : IsProbabilityMeasure (g.conditionalFine φ t b U S h.Z V))
    (hlaw : ∀ q ∈ chart t.τ, IsProbabilityMeasure (h.law (q, V)))
    {B : Set (Config g.Y n)} (hB : MeasurableSet B) :
    g.reverseJoint φ t b U S h V {z | z.1.2 ∈ B} = B.indicator 1 V := by
  have hc : MeasurableSet (chart t.τ : Set (Config g.X n)) := (isOpen_chart t.τ).measurableSet
  have hs : MeasurableSet {z : (Config g.X n × Config g.Y n) × Γ | z.1.2 ∈ B} :=
    hB.preimage (measurable_snd.comp measurable_fst)
  have hone : ∫⁻ q in chart t.τ, ENNReal.ofReal (g.regularIntegrand φ t b U S h.Z q V /
      g.regularFactor φ t b U S h.Z V) ∂productUnif g.X n = 1 := by
    have h1 := hprob.measure_univ
    rwa [Grid.conditionalFine, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h1
  rw [← lintegral_indicator_one hs, lintegral_reverseJoint φ t b U S h hw V hi
    (measurable_one.indicator hs)]
  have he : ∀ q ∈ chart t.τ, ∫⁻ z, ({z : (Config g.X n × Config g.Y n) × Γ | z.1.2 ∈ B}
      ).indicator 1 z ∂h.joint (q, V) = B.indicator 1 V := fun q hq => by
    rw [lintegral_indicator_one hs]
    exact joint_preimage_fst h (q, V) (hlaw q hq) (hB.preimage measurable_snd)
  have hne : (B.indicator 1 V : ℝ≥0∞) ≠ ∞ := by
    by_cases hV : V ∈ B <;> simp [hV]
  refine (setLIntegral_congr_fun hc fun q hq => by rw [he q hq]).trans ?_
  rw [lintegral_mul_const' _ _ hne, hone, one_mul]

omit hw in
/-- The factor of the regular integrand which does not contain the history partition. -/
private theorem continuousOn_smooth_factor (ht : t.Valid) (hU : ContinuousOn U (chart t.τ))
    (hS : ContinuousOn S (chart t.τ))
    (hmean : ∀ q : Config g.X n, q ∈ chart t.τ → ∀ Y, g.mean φ q Y ≠ 0) :
    ContinuousOn (fun z : Config g.X n × Config g.Y n =>
      Real.exp (-b * (U z.1 + g.Wzero φ z.1 z.2 + t.Dres z.1 (S z.2))) *
        ∏ x, t.ξ (residualChord z.1 (S z.2) x))
      ((chart t.τ : Set (Config g.X n)) ×ˢ (chart t.τ : Set (Config g.Y n))) := by
  set D := (chart t.τ : Set (Config g.X n)) ×ˢ (chart t.τ : Set (Config g.Y n)) with hD
  have hfst : Set.MapsTo Prod.fst D (chart t.τ : Set (Config g.X n)) := fun z hz => hz.1
  have hsnd : Set.MapsTo Prod.snd D (chart t.τ : Set (Config g.Y n)) := fun z hz => hz.2
  have hUz : ContinuousOn (fun z : Config g.X n × Config g.Y n => U z.1) D :=
    hU.comp continuousOn_fst hfst
  have hSz : ContinuousOn (fun z : Config g.X n × Config g.Y n => S z.2) D :=
    hS.comp continuousOn_snd hsnd
  have hres (x : g.X) :
      ContinuousOn (fun z : Config g.X n × Config g.Y n => residualChord z.1 (S z.2) x) D := by
    unfold residualChord
    refine ContinuousOn.norm (ContinuousOn.sub ?_ ?_)
    · have hc : Continuous (fun z : Config g.X n × Config g.Y n => (z.1 x : Amb n)) := by
        fun_prop
      exact hc.continuousOn
    · exact (continuous_subtype_val.comp (continuous_apply x)).comp_continuousOn hSz
  have hnoise (Y : g.Y) :
      ContinuousOn (fun z : Config g.X n × Config g.Y n => g.noiseChord φ z.1 z.2 Y) D := by
    have hm : Continuous (fun z : Config g.X n × Config g.Y n => g.mean φ z.1 Y) := by
      unfold Grid.mean
      refine continuous_finsetSum _ fun x _ => ?_
      have hc : Continuous (fun z : Config g.X n × Config g.Y n => (z.1 x : Amb n)) := by
        fun_prop
      exact (continuous_const (y := g.Q φ Y x)).smul hc
    have hv : Continuous (fun z : Config g.X n × Config g.Y n => (z.2 Y : Amb n)) :=
      continuous_subtype_val.comp ((continuous_apply Y).comp continuous_snd)
    unfold Grid.noiseChord hat
    refine ContinuousOn.norm (hv.continuousOn.sub ?_)
    exact (hm.norm.continuousOn.inv₀ fun z hz =>
      norm_ne_zero_iff.mpr (hmean z.1 hz.1 Y)).smul hm.continuousOn
  have hW : ContinuousOn (fun z : Config g.X n × Config g.Y n => g.Wzero φ z.1 z.2) D := by
    unfold Grid.Wzero
    exact continuousOn_finsetSum _ fun Y _ => ((hnoise Y).pow 2).div_const 2
  have hDres : ContinuousOn
      (fun z : Config g.X n × Config g.Y n => t.Dres z.1 (S z.2)) D := by
    unfold Tests.Dres
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun x _ =>
      (penalty_smooth t _).continuous.comp_continuousOn (hres x))
  refine (continuousOn_const.mul ((hUz.add hW).add hDres)).rexp.mul ?_
  exact continuousOn_finsetProd _ fun x _ =>
    (CompactTestSmoothness.proof t ht).1.continuous.comp_continuousOn (hres x)

/-- The reverse law is measurable in the coarse spin on the chart (P2:L1876). -/
theorem measurable_reverseJoint (ht : t.Valid) (hU : ContinuousOn U (chart t.τ))
    (hS : ContinuousOn S (chart t.τ))
    (hmean : ∀ q : Config g.X n, q ∈ chart t.τ → ∀ Y, g.mean φ q Y ≠ 0)
    (hI : ContinuousOn (g.regularFactor φ t b U S h.Z) (chart t.τ))
    (hi : ∀ V ∈ chart t.τ,
      IntegrableOn (fun q => g.regularIntegrand φ t b U S h.Z q V) (chart t.τ)
        (productUnif g.X n))
    {A : Set ((Config g.X n × Config g.Y n) × Γ)} (hA : MeasurableSet A) :
    Measurable (fun V : (chart t.τ : Set (Config g.Y n)) =>
      g.reverseJoint φ t b U S h V A) := by
  have hX : MeasurableSet (chart t.τ : Set (Config g.X n)) := (isOpen_chart t.τ).measurableSet
  have hY : MeasurableSet (chart t.τ : Set (Config g.Y n)) := (isOpen_chart t.τ).measurableSet
  have hZ : Measurable h.Z := hw.stronglyMeasurable.integral_prod_right'.measurable
  set E : Config g.X n × Config g.Y n → ℝ := fun z =>
    Real.exp (-b * (U z.1 + g.Wzero φ z.1 z.2 + t.Dres z.1 (S z.2))) *
      ∏ x, t.ξ (residualChord z.1 (S z.2) x) with hE
  set Φ : Config g.X n × Config g.Y n → ℝ := fun z =>
    ((chart t.τ : Set (Config g.X n)) ×ˢ (chart t.τ : Set (Config g.Y n))).indicator E z * h.Z z
    with hΦ
  have hΦm : Measurable Φ :=
    (measurable_indicator_of_continuousOn (hX.prod hY)
      (continuousOn_smooth_factor φ t b U S ht hU hS hmean)).mul hZ
  have hIm : Measurable (fun V : (chart t.τ : Set (Config g.Y n)) =>
      g.regularFactor φ t b U S h.Z V) :=
    (continuousOn_iff_continuous_domRestrict.mp hI).measurable
  have hκ : Measurable (fun p : Config g.X n × (chart t.τ : Set (Config g.Y n)) =>
      h.joint (p.1, p.2.val) A) :=
    (Measure.measurable_measure.mp (measurable_joint h hw) A hA).comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hm : Measurable (fun p : Config g.X n × (chart t.τ : Set (Config g.Y n)) =>
      ENNReal.ofReal (Φ (p.1, p.2.val) / g.regularFactor φ t b U S h.Z p.2) *
        h.joint (p.1, p.2.val) A) :=
    (((hΦm.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).div
      (hIm.comp measurable_snd)).ennreal_ofReal).mul hκ
  have : SFinite (productUnif g.X n) := by
    unfold productUnif sphUnif normalize
    infer_instance
  have h' := hm.lintegral_prod_left' (μ := (productUnif g.X n).restrict (chart t.τ))
  convert h' using 1
  funext V
  rw [← lintegral_indicator_one hA, lintegral_reverseJoint φ t b U S h hw V (hi V V.property)
    (measurable_one.indicator hA)]
  refine setLIntegral_congr_fun hX fun q hq => ?_
  have hval : Φ (q, V.val) = g.regularIntegrand φ t b U S h.Z q V := by
    rw [hΦ]
    simp only [Set.indicator_of_mem (show (q, V.val) ∈ (chart t.τ : Set (Config g.X n)) ×ˢ
      (chart t.τ : Set (Config g.Y n)) from ⟨hq, V.property⟩), hE, Grid.regularIntegrand]
    ring
  simp only [lintegral_indicator_one hA, hval]

end SigmaModel.HistoryObservationKernel
