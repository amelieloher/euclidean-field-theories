module

public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.Foundations.S7.Bg.Posterior
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Backward kernel for a standard Gaussian observation

Bayes' formula at the internal links of Theorem C, paper line 3287.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {X Y : Type} [Fintype X] [Fintype Y]

private noncomputable def gibbsPosterior (W : (Y → ℝ) → (X → ℝ) → ℝ) :
    Kernel (Y → ℝ) (X → ℝ) :=
  (Kernel.const _ volume).withDensity
    fun y x => ENNReal.ofReal (Real.exp (-W y x) / ∫ z, Real.exp (-W y z))

omit [Fintype Y] in
private theorem gibbsPosterior_eq {W : (Y → ℝ) → (X → ℝ) → ℝ}
    (hW : Measurable (Function.uncurry W)) (y : Y → ℝ) :
    gibbsPosterior W y = gibbsLaw (W y) := by
  have hd : Measurable (fun z : (Y → ℝ) × (X → ℝ) => Real.exp (-W z.1 z.2)) :=
    hW.neg.exp
  have hZ : Measurable (fun y => ∫ x, Real.exp (-W y x)) :=
    hd.stronglyMeasurable.integral_prod_right'.measurable
  have hq : Measurable (Function.uncurry
      (fun y x => ENNReal.ofReal (Real.exp (-W y x) / ∫ z, Real.exp (-W y z)))) :=
    (hd.div (hZ.comp measurable_fst)).ennreal_ofReal
  rw [gibbsPosterior, Kernel.withDensity_apply _ hq, Kernel.const_apply]
  rfl

/-- The prior is the mixture of the conditional Gibbs laws against the
observation law. The kernel is measurable and its slices are probability
measures at every observation value. -/
public theorem coupling_standard_observation_kernel (H : (X → ℝ) → ℝ)
    (hH : Measurable H) (hprior : HasGibbsDensity H) (T : Matrix Y X ℝ) :
    let obs := fun p : (X → ℝ) × (Y → ℝ) => T *ᵥ p.1 + p.2
    let P := (gibbsLaw H).prod (stdGaussianField Y)
    ∃ κ : Kernel (Y → ℝ) (X → ℝ), IsMarkovKernel κ ∧
      (∀ y, κ y = gibbsLaw (fun x => H x + 1 / 2 * ∑ j, ((T *ᵥ x) j - y j) ^ 2)) ∧
      κ ∘ₘ (P.map obs) = gibbsLaw H := by
  intro obs P
  have hPriorProb := hprior.isProbabilityMeasure
  have hNoiseProb : IsProbabilityMeasure (stdGaussianField Y) := by
    unfold stdGaussianField
    infer_instance
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hT : Measurable (fun x : X → ℝ => T *ᵥ x) :=
    Measurable.of_eval fun j => Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_pi_apply i)
  have ho : Measurable obs := (hT.comp measurable_fst).add measurable_snd
  have hf : P.map Prod.fst = gibbsLaw H := by
    change Measure.fst P = _
    exact Measure.fst_prod
  have hn : P.map Prod.snd = stdGaussianField Y := by
    change Measure.snd P = _
    exact Measure.snd_prod
  have hInd : IndepFun Prod.fst Prod.snd P := by
    exact indepFun_prod measurable_id measurable_id
  have hp := observationPosterior X Y ((X → ℝ) × (Y → ℝ)) P H T
    Prod.fst Prod.snd hH measurable_fst measurable_snd hInd hf hn
  let W := fun (y : Y → ℝ) (x : X → ℝ) => H x + 1 / 2 * ∑ j, ((T *ᵥ x) j - y j) ^ 2
  have hW : Measurable (Function.uncurry W) := by
    exact (hH.comp measurable_snd).add (measurable_const.mul
      (Finset.measurable_sum _ fun j _ =>
        ((((measurable_pi_apply j).comp hT).comp measurable_snd).sub
          ((measurable_pi_apply j).comp measurable_fst)).pow_const 2))
  let κ := gibbsPosterior W
  have hκ (y : Y → ℝ) : κ y = gibbsLaw (W y) := gibbsPosterior_eq hW y
  have hκP : IsMarkovKernel κ := ⟨fun y => hκ y ▸ (hp.2.1 y).isProbabilityMeasure⟩
  have hobsP : IsProbabilityMeasure (P.map obs) :=
    (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).2 hP
  refine ⟨κ, hκP, hκ, ?_⟩
  ext s hs
  let f : (X → ℝ) → ℝ := s.indicator 1
  have hfmeas : Measurable f := measurable_const.indicator hs
  have hfi : Integrable (fun p => f p.1) P :=
    (integrable_const (1 : ℝ)).indicator (measurable_fst hs)
  have hcond := (hp.2.2.2.1 f hfmeas hfi).2
  have hi : (∫ p, f p.1 ∂P) = ∫ p, (∫ x, f x ∂κ (obs p)) ∂P := by
    rw [← integral_condExp (hm := ho.comap_le)]
    exact integral_congr_ae (hcond.mono fun p hp => hp.trans
      (congrArg (fun μ : Measure (X → ℝ) => ∫ x, f x ∂μ) (hκ (obs p)).symm))
  have hm : Measurable (fun y => (κ y).real s) :=
    ((Kernel.measurable_coe κ hs).ennreal_toReal)
  have hfi' (y : Y → ℝ) : (∫ x, f x ∂κ y) = (κ y).real s := integral_indicator_one hs
  simp_rw [hfi'] at hi
  rw [← integral_map ho.aemeasurable hm.aestronglyMeasurable,
    ← integral_map measurable_fst.aemeasurable hfmeas.aestronglyMeasurable,
    hf, show (∫ x, f x ∂gibbsLaw H) = (gibbsLaw H).real s from integral_indicator_one hs] at hi
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.bind_apply hs κ.aemeasurable]
  have hiReal := integral_toReal (Kernel.measurable_coe κ hs).aemeasurable
    (μ := P.map obs) (.of_forall fun y => measure_lt_top (κ y) s)
  exact hiReal.symm.trans hi.symm

/-- The first observation has its own backward kernel, since its noise
covariance is `B/64`, as used at paper line 3291. -/
public theorem coupling_first_observation_kernel (N : ℕ) [NeZero N] (mass g : ℝ) (hg : 0 < g) :
    ∃ κ : Kernel (TorusField N) (TorusField N), IsMarkovKernel κ ∧
      (∀ y, κ y = firstPosterior N mass g y) ∧
      κ ∘ₘ (firstObservationLaw N mass g) = torusGibbs N mass g := by
  classical
  obtain ⟨hPrior, hPost, hDisintegration⟩ := firstObservationPosterior N mass g hg
  let W (y x : TorusField N) :=
    -(∑ i, (-32 * (x i - y i) ^ 2 - mass / 2 * x i ^ 2 - g / 4 * x i ^ 4))
  have hW : Measurable (Function.uncurry W) := by
    unfold W Function.uncurry
    fun_prop
  have hD (y : TorusField N) : HasGibbsDensity (W y) :=
    (hasGibbsDensity_iff_integrable _).mpr (by simpa only [W, neg_neg] using hPost y)
  let κ := gibbsPosterior W
  have hκ (y : TorusField N) : κ y = gibbsLaw (W y) := gibbsPosterior_eq hW y
  have hκ' (y : TorusField N) : κ y = firstPosterior N mass g y := by
    rw [hκ, gibbsLaw, firstPosterior]
    simp only [W, neg_neg]
  have hκP : IsMarkovKernel κ := ⟨fun y => (hκ y).symm ▸ (hD y).isProbabilityMeasure⟩
  have hgibbs : IsProbabilityMeasure (torusGibbs N mass g) :=
    ((hasGibbsDensity_iff_integrable _).mpr hPrior).isProbabilityMeasure
  have hnoise : IsProbabilityMeasure (noiseLaw N) := by
    unfold noiseLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hobs : IsProbabilityMeasure (firstObservationLaw N mass g) := by
    unfold firstObservationLaw
    have hm : Measurable (fun p : TorusField N × TorusField N => smoothing N *ᵥ p.1 + p.2) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨κ, hκP, hκ', ?_⟩
  ext s hs
  let f : TorusField N → ℝ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  have hBound (p : TorusField N × TorusField N) : |f p.1| ≤ 1 := by
    dsimp [f]
    rw [Set.indicator_apply]
    split <;> norm_num
  have hi := hDisintegration (fun p => f p.1) (hf.comp measurable_fst) ⟨1, hBound⟩
  change (∫ p, f p.1 ∂(torusGibbs N mass g).prod (noiseLaw N)) =
    ∫ y, (∫ x, f x ∂firstPosterior N mass g y) ∂firstObservationLaw N mass g at hi
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    show ((torusGibbs N mass g).prod (noiseLaw N)).map Prod.fst = torusGibbs N mass g
      from Measure.fst_prod,
    show (∫ x, f x ∂torusGibbs N mass g) = (torusGibbs N mass g).real s
      from integral_indicator_one hs] at hi
  have hfi (y : TorusField N) : (∫ x, f x ∂firstPosterior N mass g y) = (κ y).real s :=
    (integral_indicator_one hs).trans (congrArg (fun μ : Measure (TorusField N) => μ.real s) (hκ' y).symm)
  simp_rw [hfi] at hi
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.bind_apply hs κ.aemeasurable]
  have hiReal := integral_toReal (Kernel.measurable_coe κ hs).aemeasurable
    (μ := firstObservationLaw N mass g) (.of_forall fun y => measure_lt_top (κ y) s)
  exact hiReal.symm.trans hi.symm

end Phi44.Proofs
