module

import KPZ.Proofs.Sec06.OneStep.Representation
public import KPZ.Proofs.Sec06.Futures.Profiles
public import KPZ.Proofs.Sec05.Trial.Signed
import KPZ.Proofs.Sec05.Trial.Transfer
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Finite signed kernel representations of the strength-free trial tests in
Step 2 of the proof of Lemma 6.6 and the proof of Lemma 6.7. -/

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal

namespace KPZ.Futures

open KPZ.Trial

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

private theorem profileTrial_represented_aux (η : Mollifier) {d : ℝ} (hd : 0 < d)
    (hd₁ : d ≤ 1) {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T)
    (D : ℕ → ℝ) (hD : ∀ j, D j ∈ Ioc (0 : ℝ) 1) (n : ℕ) (j c : ℕ) :
    Represented (fun f (p : ℝ × (Fin (n + 2 * j) → Plane)) =>
      profileTrialTest η d l s D f j (truncTime T p.1) c p.2) := by
  induction j generalizing c with
  | zero =>
    by_cases hc : c = 0
    · let g (p : ℝ × (Fin n → Plane)) := ((s,s + truncTime T p.1),p.2)
      have hg : Measurable g := (measurable_const.prodMk
        (((measurable_truncTime T).comp measurable_fst).const_add s)).prodMk measurable_snd
      have hm : IsMarkovKernel (transferKernel l n) := transferKernel_markov hl hlt n
      refine Trial.OneStep.represented_congr
        ((Represented.ofKernel (transferKernel l n)).comap hg) ?_
      intro f hf _ p
      simp only [profileTrialTest, ite_eq_left hc, g, ← transferKernel_integral hs f hf]
    · simp only [profileTrialTest, ite_eq_right hc, Pi.zero_apply]
      exact
        (Represented.zero (E := (Fin n → Plane)) (A := ℝ × (Fin n → Plane)))
  | succ j ih =>
    let W := periodize l (trialProfile η d (D j))
    obtain ⟨hW, B, hB⟩ := profileMultiplier_bounded η hd hd₁ (hD j).1 (hD j).2 hl hlt
    have hI := Trial.OneStep.represented_insertion W hW hB
      (fun b f (p : ℝ × (Fin (n + 2*j) → Plane)) =>
        profileTrialTest η d l s D f j (truncTime T p.1) b p.2) ih c
    have hP := Trial.OneStep.represented_transfer hl hlt (n + 2*j + 2) s hI
    let A := ℝ × (Fin (n + 2*j + 2) → Plane)
    let g (p : A × ℝ) := ((p.2,truncTime T p.1.1),p.1.2)
    have hg : Measurable g := (measurable_snd.prodMk
      ((measurable_truncTime T).comp measurable_fst.fst)).prodMk measurable_fst.snd
    let κ := timeKernel T (fun p : A => truncTime T p.1)
    have hκ : IsFiniteKernel κ := timeKernel_finite _ _
    refine Trial.OneStep.represented_congr
      (Trial.OneStep.represented_integrate_param (hP.comap hg) κ) ?_
    intro f hf hC p
    have ht := truncTime_mem hT p.1
    rw [show κ p = volume.restrict (Ioc 0 (truncTime T p.1)) from
      timeKernel_apply ((measurable_truncTime T).comp measurable_fst) p ht.2]
    simp only [profileTrialTest, intervalIntegral.integral_of_le ht.1, g]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have htr := truncTime_eq ⟨hr.1.le, hr.2.trans ht.2⟩
    simp only [htr]
    have hsr : 0 < s+r := by linarith [hr.1]
    have hIm : Measurable (insertion W (profileTrialTest η d l s D f j r) c) := by
      obtain ⟨ν,μ,_,_,he⟩ := hI
      have hEq (X : Fin (n + 2*j + 2) → Plane) := he f hf hC (r,X)
      simp only [htr] at hEq
      rw [funext hEq]
      exact ((hf.stronglyMeasurable.integral_kernel).measurable.comp
          (measurable_const.prodMk measurable_id)).sub
        ((hf.stronglyMeasurable.integral_kernel).measurable.comp
          (measurable_const.prodMk measurable_id))
    exact (transferKernel_integral hsr _ hIm p.2).symm

/-- Each profile trial test is the integral against a finite signed kernel. -/
public theorem profileTrial_represented (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T)
    (D : ℕ → ℝ) (hD : ∀ j, D j ∈ Ioc (0 : ℝ) 1) (n q c : ℕ) :
    Represented (fun (f : (Fin n → Plane) → ℝ) Z => profileTrialTest η d l s D f q T c Z) := by
  have h := (profileTrial_represented_aux η hd hd₁ hl hlt hs hT D hD n q c).comap
    ((measurable_const (a := T)).prodMk (measurable_id (α := Fin (n+2*q) → Plane)))
  simpa only [id_eq, truncTime_eq (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩)] using h

end KPZ.Futures
