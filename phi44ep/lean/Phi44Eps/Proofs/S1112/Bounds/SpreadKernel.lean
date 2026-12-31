module

public import Phi44Eps.Proofs.S1112.Bounds.KernelMeasurable
import Phi44Eps.Proofs.S1112.Bounds.Dilation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The spread law as a measurable family

Paper lines 4411–4415. The positive convolution exponential is measurable
in its lower cutoff and even in the spatial variable.
-/

open MeasureTheory Set Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Bounds

private theorem cut_integrand_measurable (ε : ℝ) [IsFiniteMeasure (fixedProfile ε)] :
    Measurable (fun p : ℝ × Space => ∫ y, cutDensity ε p.1 (p.2 - y) ∂fixedCutCov ε p.1) := by
  have hm : Measurable (fun p : (ℝ × Space) × Space => cutDensity ε p.1.1 (p.1.2 - p.1.1 • p.2)) := by
    unfold cutDensity spaceHeatKernel cutMass
    fun_prop
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := fixedProfile ε)
  have he (p : ℝ × Space) : (∫ y, cutDensity ε p.1 (p.2 - y) ∂fixedCutCov ε p.1) =
      (ENNReal.ofReal (fixedScaledChi ε * p.1 ^ alphaExp ε)).toReal * ∫ z, cutDensity ε p.1 (p.2 - p.1 • z) ∂fixedProfile ε := by
    rw [fixedCutCov, integral_smul_measure, smul_eq_mul, integral_map (by fun_prop) (by unfold cutDensity spaceHeatKernel; fun_prop)]
  simp_rw [he]
  exact (by fun_prop : Measurable fun p : ℝ × Space => (ENNReal.ofReal (fixedScaledChi ε * p.1 ^ alphaExp ε)).toReal).mul hi.measurable

private theorem spreadDensity_joint (ε r : ℝ) [IsFiniteMeasure (fixedProfile ε)] :
    Measurable (fun p : Ioo (0 : ℝ) r × Space => spreadDensity ε p.1 r p.2) := by
  let Z := (Ioo (0 : ℝ) r × Space) × ℝ
  let F : Z → ℝ := fun p =>
    if p.2 ∈ Ioc (p.1.1 : ℝ) r then (∫ y, cutDensity ε p.2 (p.1.2 - y) ∂fixedCutCov ε p.2) / p.2 else 0
  have hfst : Measurable (fun p : Z => (p.1.1 : ℝ)) := measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have hsnd : Measurable (fun p : Z => p.2) := measurable_snd
  have hx : Measurable (fun p : Z => p.1.2) := measurable_snd.comp measurable_fst
  have hpair : Measurable (fun p : Z => (p.2, p.1.2)) := hsnd.prodMk hx
  have hI : MeasurableSet {p : Z | p.2 ∈ Ioc (p.1.1 : ℝ) r} := (measurableSet_lt hfst hsnd).inter (measurableSet_le hsnd measurable_const)
  have hpart : Measurable (fun p : Z => (∫ y, cutDensity ε p.2 (p.1.2 - y) ∂fixedCutCov ε p.2) / p.2) := ((cut_integrand_measurable ε).comp hpair).div hsnd
  have hF : Measurable F := hpart.ite hI measurable_const
  have hi := hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have he (p : Ioo (0 : ℝ) r × Space) : spreadDensity ε p.1 r p.2 = ∫ t, F (p, t) := by
    rw [spreadDensity, intervalIntegral.integral_of_le p.1.property.2.le, ← integral_indicator measurableSet_Ioc]
    congr 1
    funext t
    by_cases h : t ∈ Ioc (p.1 : ℝ) r
    · rw [indicator_of_mem h]
      dsimp [F]
      rw [ite_eq_left h]
    · rw [indicator_of_notMem h]
      dsimp [F]
      rw [ite_eq_right h]
  simp_rw [he]
  exact hi.measurable

private theorem finite_convPow (μ : Measure Space) [IsFiniteMeasure μ] (j : ℕ) : IsFiniteMeasure (convPow μ j) := by
  induction j with
  | zero => rw [convPow]; infer_instance
  | succ j ih => rw [convPow, Measure.conv]; infer_instance

private theorem measurable_convPow {T : Type*} [MeasurableSpace T] (μ : T → Measure Space) [∀ t, IsFiniteMeasure (μ t)]
    (hm : Measurable μ) (j : ℕ) : Measurable (fun t => convPow (μ t) j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
      have hf (t : T) : IsFiniteMeasure (convPow (μ t) j) := finite_convPow _ _
      have h := measurable_prod_family ih hm
      exact (Measure.measurable_map _ (by fun_prop : Measurable fun p : Space × Space => p.1 + p.2)).comp h

public theorem spreadLaw_measurable (ε r : ℝ) [IsFiniteMeasure (fixedProfile ε)]
    (hfinite : ∀ s ∈ Ioo (0 : ℝ) r, IsFiniteMeasure (spreadLaw ε s r)) :
    Measurable (fun s : Ioo (0 : ℝ) r => spreadLaw ε s r) := by
  let μ : Ioo (0 : ℝ) r → Measure Space := fun s => volume.withDensity fun x => ENNReal.ofReal (spreadDensity ε s r x)
  have hm : Measurable μ := measurable_withDensity ((spreadDensity_joint ε r).ennreal_ofReal)
  have hμ (s : Ioo (0 : ℝ) r) : IsFiniteMeasure (μ s) := by
    have := hfinite s s.property
    have hle : μ s ≤ spreadLaw ε s r := by
      unfold spreadLaw
      have hh := Measure.le_sum (fun j : ℕ => ENNReal.ofReal ((j.factorial : ℝ)⁻¹) • convPow (μ s) j) 1
      simpa [convPow_one] using hh
    exact ⟨(hle univ).trans_lt (measure_lt_top _ _)⟩
  rw [Measure.measurable_measure]
  intro E hE
  simp only [spreadLaw, Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul]
  exact Measurable.tsum fun j => measurable_const.mul ((Measure.measurable_coe hE).comp (measurable_convPow μ hm j))

private theorem spreadDensity_even (ε s r : ℝ) (hs : 0 < s) (hsr : s < r)
    (hP : ∀ t > 0, IsEvenMeasure (fixedCutCov ε t)) (x : Space) : spreadDensity ε s r (-x) = spreadDensity ε s r x := by
  rw [spreadDensity, spreadDensity]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hsr.le] at ht
  have ht0 : 0 < t := hs.trans_le ht.1
  have hh : (∫ y, cutDensity ε t (-x - y) ∂fixedCutCov ε t) = ∫ y, cutDensity ε t (x - y) ∂fixedCutCov ε t := by
    conv_lhs => rw [← show (fixedCutCov ε t).map (fun y => -y) = fixedCutCov ε t from hP t ht0]
    rw [integral_map measurable_neg.aemeasurable (by unfold cutDensity spaceHeatKernel; fun_prop)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change cutDensity ε t (-x - -y) = cutDensity ε t (x - y)
    rw [show -x - -y = -(x - y) by abel]
    simp only [cutDensity, spaceHeatKernel, norm_neg]
  rw [hh]

private theorem even_convPow {μ : Measure Space} [IsFiniteMeasure μ] (he : IsEvenMeasure μ) (j : ℕ) : IsEvenMeasure (convPow μ j) := by
  induction j with
  | zero => simp [convPow, IsEvenMeasure]
  | succ j ih =>
    have := finite_convPow μ j
    unfold IsEvenMeasure at ih he ⊢
    rw [convPow, Measure.conv, Measure.map_map measurable_neg (by fun_prop)]
    have hh : (fun x : Space => -x) ∘ (fun p : Space × Space => p.1 + p.2) = (fun p : Space × Space => p.1 + p.2) ∘ Prod.map Neg.neg Neg.neg := by funext p; simp [add_comm]
    rw [hh, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ measurable_neg measurable_neg, ih, he]

private theorem spreadBase_even (ε s r : ℝ) (hs : 0 < s) (hsr : s < r)
    (hP : ∀ t > 0, IsEvenMeasure (fixedCutCov ε t)) : IsEvenMeasure ((volume : Measure Space).withDensity fun x => ENNReal.ofReal (spreadDensity ε s r x)) := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply measurable_neg hS, withDensity_apply _ (measurable_neg hS), withDensity_apply _ hS, ← lintegral_indicator (measurable_neg hS), ← lintegral_indicator hS,
    ← lintegral_neg_eq_self (S.indicator fun x => ENNReal.ofReal (spreadDensity ε s r x))]
  refine lintegral_congr fun x => ?_
  by_cases hx : -x ∈ S
  · rw [indicator_of_mem (show x ∈ (fun x => -x) ⁻¹' S from hx), indicator_of_mem hx, spreadDensity_even ε s r hs hsr hP x]
  · rw [indicator_of_notMem (show x ∉ (fun x => -x) ⁻¹' S from hx), indicator_of_notMem hx]

public theorem spreadLaw_even (ε s r : ℝ) (hs : 0 < s) (hsr : s < r) [IsFiniteMeasure (fixedProfile ε)]
    (hP : ∀ t > 0, IsEvenMeasure (fixedCutCov ε t)) [IsFiniteMeasure (spreadLaw ε s r)] : IsEvenMeasure (spreadLaw ε s r) := by
  let μ := volume.withDensity fun x => ENNReal.ofReal (spreadDensity ε s r x)
  have hμ : IsFiniteMeasure μ := by
    have hle : μ ≤ spreadLaw ε s r := by
      unfold spreadLaw
      have hh := Measure.le_sum (fun j : ℕ => ENNReal.ofReal ((j.factorial : ℝ)⁻¹) • convPow μ j) 1
      simpa [convPow_one] using hh
    exact ⟨(hle univ).trans_lt (measure_lt_top _ _)⟩
  have hμeven : IsEvenMeasure μ := spreadBase_even ε s r hs hsr hP
  unfold IsEvenMeasure spreadLaw
  rw [Measure.map_sum measurable_neg.aemeasurable]
  congr 1
  funext j
  change (ENNReal.ofReal ((j.factorial : ℝ)⁻¹) • convPow μ j).map (fun x => -x) = _
  rw [Measure.map_smul _ measurable_neg.aemeasurable, show (convPow μ j).map (fun x => -x) = convPow μ j from even_convPow hμeven j]

end Phi44Eps.Proofs.Bounds
