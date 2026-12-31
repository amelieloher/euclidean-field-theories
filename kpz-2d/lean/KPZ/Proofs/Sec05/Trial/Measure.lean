module

import KPZ.Proofs.Sec05.Comparison.Measure
import KPZ.Proofs.Sec06.OneStep.Representation
public import KPZ.Statements.Sec05.Interval
import KPZ.Proofs.Sec05.Trial.Transfer
import KPZ.Proofs.Sec05.Trial.Signed
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The trial measure

The finite kernel representation of each iterated integral in Definition 5.14.
-/

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal

namespace KPZ.Trial

private noncomputable def truncTime (T t : ℝ) : ℝ := min T (max 0 t)

private theorem measurable_truncTime (T : ℝ) : Measurable (truncTime T) :=
  measurable_const.min (measurable_const.max measurable_id)

private theorem truncTime_eq {T t : ℝ} (ht : t ∈ Icc 0 T) : truncTime T t = t := by
  rw [truncTime, max_eq_right ht.1, min_eq_right ht.2]

private theorem truncTime_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    truncTime T t ∈ Icc 0 T :=
  ⟨le_min hT (le_max_left _ _), min_le_left _ _⟩

private noncomputable def timeKernel {A : Type*} [MeasurableSpace A]
    (T : ℝ) (a : A → ℝ) : Kernel A ℝ :=
  (Kernel.const A (volume.restrict (Ioc 0 T))).withDensity
    (fun p r => (Iic (a p)).indicator 1 r)

private theorem timeKernel_finite {A : Type*} [MeasurableSpace A]
    (T : ℝ) (a : A → ℝ) : IsFiniteKernel (timeKernel T a) :=
  Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top fun _ _ => indicator_le_self' (fun _ _ => zero_le_one) _

private theorem timeKernel_apply {A : Type*} [MeasurableSpace A]
    {T : ℝ} {a : A → ℝ} (ha : Measurable a) (p : A) (hp : a p ≤ T) :
    timeKernel T a p = volume.restrict (Ioc 0 (a p)) := by
  have hm : Measurable (Function.uncurry (fun p r => (Iic (a p)).indicator (1 : ℝ → ℝ≥0∞) r)) :=
    measurable_one.indicator (measurableSet_le measurable_snd (ha.comp measurable_fst))
  rw [timeKernel, Kernel.withDensity_apply _ hm, Kernel.const_apply,
    withDensity_indicator measurableSet_Iic, withDensity_one,
    Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext r
  simp only [mem_inter_iff, mem_Iic, mem_Ioc]
  exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hp⟩⟩

private theorem trial_represented (η : Mollifier) {d v : ℝ} (hd : 0 < d) {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T)
    (D : ℕ → ℝ) (hD : ∀ j, 0 < D j) (n : ℕ) (j c : ℕ) :
    Represented (fun f (p : ℝ × (Fin (n + 2 * j) → Plane)) =>
      trialTest η d v l s D f j (truncTime T p.1) c p.2) := by
  induction j generalizing c with
  | zero =>
    by_cases hc : c = 0
    · let g (p : ℝ × (Fin n → Plane)) := ((s,s + truncTime T p.1),p.2)
      have hg : Measurable g := (measurable_const.prodMk
        (((measurable_truncTime T).comp measurable_fst).const_add s)).prodMk measurable_snd
      have hm : IsMarkovKernel (transferKernel l n) := transferKernel_markov hl hlt n
      refine OneStep.represented_congr ((Represented.ofKernel (transferKernel l n)).comap hg) ?_
      intro f hf _ p
      simp only [trialTest, ite_eq_left hc, g, ← transferKernel_integral hs f hf]
    · simp only [trialTest, ite_eq_right hc, Pi.zero_apply]
      exact
        (Represented.zero (E := (Fin n → Plane)) (A := ℝ × (Fin n → Plane)))
  | succ j ih =>
    let W := periodize l (referenceMultiplier η d v (D j))
    obtain ⟨B,hB⟩ := bounded_multiplier (v := v) η hd (hD j) hl hlt
    have hW : Measurable W := (continuous_multiplier η hd (hD j) hl hlt).measurable
    have hI := OneStep.represented_insertion W hW hB
      (fun b f (p : ℝ × (Fin (n + 2*j) → Plane)) =>
        trialTest η d v l s D f j (truncTime T p.1) b p.2) ih c
    have hP := OneStep.represented_transfer hl hlt (n + 2*j + 2) s hI
    let A := ℝ × (Fin (n + 2*j + 2) → Plane)
    let g (p : A × ℝ) := ((p.2,truncTime T p.1.1),p.1.2)
    have hg : Measurable g := (measurable_snd.prodMk
      ((measurable_truncTime T).comp measurable_fst.fst)).prodMk measurable_fst.snd
    let κ := timeKernel T (fun p : A => truncTime T p.1)
    have hκ : IsFiniteKernel κ := timeKernel_finite _ _
    refine OneStep.represented_congr (OneStep.represented_integrate_param (hP.comap hg) κ) ?_
    intro f hf hC p
    have ht := truncTime_mem hT p.1
    rw [show κ p = volume.restrict (Ioc 0 (truncTime T p.1)) from
      timeKernel_apply ((measurable_truncTime T).comp measurable_fst) p ht.2]
    simp only [trialTest, intervalIntegral.integral_of_le ht.1, g]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have htr := truncTime_eq ⟨hr.1.le, hr.2.trans ht.2⟩
    simp only [htr]
    have hsr : 0 < s+r := by linarith [hr.1]
    have hIm : Measurable (insertion W (trialTest η d v l s D f j r) c) := by
      obtain ⟨ν,μ,_,_,he⟩ := hI
      have hEq (X : Fin (n + 2*j + 2) → Plane) := he f hf hC (r,X)
      simp only [htr] at hEq
      rw [funext hEq]
      exact ((hf.stronglyMeasurable.integral_kernel).measurable.comp
          (measurable_const.prodMk measurable_id)).sub
        ((hf.stronglyMeasurable.integral_kernel).measurable.comp
          (measurable_const.prodMk measurable_id))
    exact (transferKernel_integral hsr _ hIm p.2).symm

public theorem endpoint_product {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∃ κ : Kernel Height (Fin n → Plane), IsMarkovKernel κ ∧
      ∀ h : Height, IsPeriodic l h → κ h = Measure.pi (fun _ => maximiser s h 0) := by
  obtain ⟨κ, hκ, he⟩ := Foundations.maximiserMeasurable.2.2.2 s hs l hl hlt 0
  let ν : Kernel Height (Fin n → Plane) :=
    ⟨fun h => Measure.pi (fun _ => κ h), Comparison.measurable_probability_pi κ n⟩
  refine ⟨ν, ⟨fun h => inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => κ h)))⟩,
    fun h hh => ?_⟩
  change Measure.pi (fun _ : Fin n => κ h) = _
  rw [he h hh]

end KPZ.Trial

namespace KPZ

open Trial

/-- Definition 5.14, coefficientwise as a difference of finite kernels. -/
public theorem trialMeasure : TrialMeasure.Stmt := by
  classical
  intro η d v l hd _ hl hlt s T D hs hT hD n i c
  have hl₀ := zero_lt_one.trans_le hl
  have hst : 0 < s + T := by linarith
  choose κ hκ hκeq using fun j : ℕ => endpoint_product hl₀ hlt hst (n + 2*j)
  let F (j : ℕ) (f : (Fin n → Plane) → ℝ) (h : Height) :=
    ∫ X, trialTest η d v l s D f j T c X ∂κ j h
  have hF (j : ℕ) : Represented (F j) := by
    have := hκ j
    have h := (trial_represented (v := v) η hd hl₀ hlt hs hT D hD n j c).comap
      (show Measurable (fun X : Fin (n + 2*j) → Plane => (T,X)) from
        measurable_const.prodMk measurable_id)
    have ht : truncTime T T = T := truncTime_eq ⟨hT, le_rfl⟩
    simpa only [F, ht] using h.integrate (κ j)
  obtain ⟨μ,ν,hμ,hν,h⟩ := Represented.sum (Finset.range (i + 1)) (fun j _ => hF j)
  refine ⟨μ,ν,hμ,hν,fun h₀ hh f hf hC _ => ?_⟩
  rw [← h f hf hC h₀]
  simp only [trialIntegral, F, hκeq _ _ hh]

end KPZ
