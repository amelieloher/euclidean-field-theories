module

public import SigmaModel.Statements.Prob.Entropy
public import SigmaModel.Proofs.Prob.Entropy.Density
public import SigmaModel.Proofs.Prob.Entropy.KernelDensity
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Entropy of mixtures (P2:L5870–5873)
Marginal data processing followed by concavity of the logarithm.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

namespace ProbEntropy

private theorem mean_between {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} {a b : ℝ} (hf : Integrable f μ)
    (hb : ∀ x, a ≤ f x ∧ f x ≤ b) : a ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ b :=
  ⟨by simpa using integral_mono (integrable_const a) hf (fun x => (hb x).1),
    by simpa using integral_mono hf (integrable_const b) (fun x => (hb x).2)⟩

private theorem log_jensen {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} {a b : ℝ} (ha : 0 < a)
    (hf : Measurable f) (hb : ∀ x, a ≤ f x ∧ f x ≤ b) :
    (∫ x, Real.log (f x) ∂μ) ≤ Real.log (∫ x, f x ∂μ) := by
  have hs : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun _ hx => ha.trans_le hx.1
  exact (strictConcaveOn_log_Ioi.concaveOn.subset hs (convex_Icc a b)).le_map_integral
    (Real.continuousOn_log.mono (fun _ hx => (hs hx).ne')) isClosed_Icc
    (Filter.Eventually.of_forall hb) (integrable_between μ hf hb)
    (integrable_log_between μ ha hf hb)

private theorem mixture : ProbEntropyMixture.Stmt := by
  intro U Y _ _ μ ν _ _ ρ _ p K _ a b ha hab hp hb hK
  let m : Y → ℝ := fun y => ∫ u, p (u,y) ∂ν
  have hm : Measurable m := hp.stronglyMeasurable.integral_prod_left'.measurable
  have hpi : ∀ y, Integrable (fun u => p (u,y)) ν := fun y =>
    integrable_between ν (hp.comp (measurable_id.prodMk measurable_const))
      (fun u => hb (u,y))
  have hmb : ∀ y, a ≤ m y ∧ m y ≤ b := fun y =>
    mean_between ν (hpi y) (fun u => hb (u,y))
  have hν : ν.bind K = ρ.withDensity (fun y => ENNReal.ofReal (m y)) :=
    mixture_density ν ρ K p hp (fun z => ha.le.trans (hb z).1) hpi hK
  have hprod : μ.prod (ν.bind K) =
      (μ.prod ρ).withDensity (fun z => ENNReal.ofReal (m z.2)) := by
    rw [hν, prod_withDensity_right hm.ennreal_ofReal]
  obtain ⟨hfin, hkl⟩ := klDiv_positive_densities (μ.prod ρ) p (fun z => m z.2) ha
    hp (hm.comp measurable_snd) (fun z => ⟨(hb z).1, (hb z).2, hmb z.2⟩)
    (μ ⊗ₘ K) (μ.prod (ν.bind K)) (joint_density μ ρ K p hp hK) hprod
  have hdp := klDiv_map_le (μ := μ ⊗ₘ K) (ν := μ.prod (ν.bind K)) measurable_snd
  have hmap : (μ ⊗ₘ K).map Prod.snd = μ.bind K := Measure.snd_compProd μ K
  rw [hmap, Measure.map_snd_prod, measure_univ, one_smul] at hdp
  have hfin' := ne_top_of_le_ne_top hfin hdp
  refine ⟨hfin', (ENNReal.toReal_mono hfin hdp).trans ?_⟩
  rw [hkl]
  have hlog : (∫ z, Real.log (m z.2) ∂(μ ⊗ₘ K)) =
      ∫ y, Real.log (m y) ∂(μ.bind K) := by
    rw [← hmap, integral_map measurable_snd.aemeasurable hm.log.aestronglyMeasurable]
  have hJ : (∫ z, Real.log (p z) ∂(ν.prod (μ.bind K))) ≤
      ∫ y, Real.log (m y) ∂(μ.bind K) := by
    have hi := integrable_log_between (ν.prod (μ.bind K)) ha hp hb
    rw [integral_prod_symm _ hi]
    exact integral_mono hi.integral_prod_right (integrable_log_between _ ha hm hmb)
      (fun y => log_jensen ν ha (hp.comp (measurable_id.prodMk measurable_const))
        (fun u => hb (u,y)))
  rw [hlog]
  linarith

end ProbEntropy

theorem ProbEntropyMixture.proof : ProbEntropyMixture.Stmt := ProbEntropy.mixture

end SigmaModel
