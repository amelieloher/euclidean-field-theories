module

public import SigmaModel.Proofs.Euclid.Pair.ResponseSections
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Integrating the heat response
P2:L2584–2586. Each exponential time integral contributes 2/γ.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.EuclidPair

noncomputable section

private theorem decay_integral {γ : ℝ} (hγ : 0 < γ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-γ*t/2)) = 2/γ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := γ/2)
    (by norm_num) (by positivity)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
  convert h using 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    ring
  · ring

private theorem time_decay_integral {γ : ℝ} (hγ : 0 < γ) :
    (∫ t in Ioi (0 : ℝ), t * Real.exp (-γ*t/2)) = (2/γ)^2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := γ/2)
    (by norm_num) (by positivity)
  simp only [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
    show Real.Gamma 2 = 1 by simp, mul_one] at h
  convert h using 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    ring
  · ring

private theorem decay_integrable {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun t : ℝ => Real.exp (-γ*t/2)) (Ioi 0) := by
  by_contra h
  have he := integral_undef h
  rw [decay_integral hγ] at he
  exact (ne_of_gt (div_pos (by norm_num) hγ)) he

private theorem time_decay_integrable {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-γ*t/2)) (Ioi 0) := by
  by_contra h
  have he := integral_undef h
  rw [time_decay_integral hγ] at he
  exact (ne_of_gt (by positivity : 0 < (2/γ)^2)) he

variable {ι S Ω : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
  [MeasurableSpace S] [MeasurableSpace Ω] {d : ℕ} {ν : Measure S} [IsProbabilityMeasure ν]
  {η : Measure Ω} [IsProbabilityMeasure η] {p : ℝ≥0} {γ a M : ℝ}
  (Q : ResponseData (ι := ι) (d := d) (ν.prod η) p γ a M)

@[expose] def ResponseData.average (z : S) (t : ℝ) (x : ι) : EuclideanSpace ℝ (Fin d) :=
  ∫ ξ, Q.response (z,ξ) t x ∂η

omit [IsProbabilityMeasure ν] in
theorem ResponseData.average_measurable (x : ι) :
    Measurable (fun z : S × ℝ => Q.average z.1 z.2 x) := by
  have hm : Measurable (fun p : (S × ℝ) × Ω => Q.response (p.1.1,p.2) p.1.2 x) :=
    (Q.response_measurable x).comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
      measurable_fst.snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := η)).measurable

theorem ResponseData.average_bound (hp : 2 ≤ p) (x : ι) (t : ℝ) (ht : 0 ≤ t) :
    MemLp (fun z => Q.average z t x) (p : ℝ≥0∞) ν ∧
      lpNorm (fun z => Q.average z t x) (p : ℝ≥0∞) ν ≤
      Real.exp (-γ*t/2) * Q.sourceBudget x +
        t * Real.exp (-γ*t/2) * Q.hessianBudget x := by
  have hm : Measurable (fun z : S × Ω => Q.response z t x) := by
    change Measurable ((fun z : (S × Ω) × ℝ => Q.response z.1 z.2 x) ∘
      (fun z : S × Ω => (z,t)))
    exact (Q.response_measurable x).comp (measurable_id.prodMk measurable_const)
  have hs := Q.section_bound hp x t ht
  have hh := product_average_lp ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hp)
    hm.stronglyMeasurable hs.1
  exact ⟨hh.1,hh.2.trans hs.2⟩

/-- The two integrations in the response representation preserve the local
bound and give the exact kernel constants. -/
theorem ResponseData.integrated_bound (hp : 2 ≤ p) (x : ι) :
    MemLp (fun z => ∫ t in Ioi (0 : ℝ), Q.average z t x) (p : ℝ≥0∞) ν ∧
      lpNorm (fun z => ∫ t in Ioi (0 : ℝ), Q.average z t x) (p : ℝ≥0∞) ν ≤
        (2/γ) * Q.sourceBudget x + (2/γ)^2 * Q.hessianBudget x := by
  let g (t : ℝ) := Real.exp (-γ*t/2) * Q.sourceBudget x +
    t * Real.exp (-γ*t/2) * Q.hessianBudget x
  let κ := volume.restrict (Ioi (0 : ℝ))
  have hg : Integrable g κ :=
    ((decay_integrable Q.hW.1).mul_const _).add ((time_decay_integrable Q.hW.1).mul_const _)
  have hgn : ∀ᵐ t ∂κ, 0 ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact add_nonneg (mul_nonneg (Real.exp_nonneg _) (Q.budget_nonneg x).1)
      (mul_nonneg (mul_nonneg ht.le (Real.exp_nonneg _)) (Q.budget_nonneg x).2)
  have hsec : ∀ᵐ t ∂κ, MemLp (fun z => Q.average z t x) (p : ℝ≥0∞) ν ∧
      lpNorm (fun z => Q.average z t x) (p : ℝ≥0∞) ν ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Q.average_bound hp x t ht.le
  have h := integral_lpNorm_le ((by norm_num : (1 : ℝ≥0) < 2).trans_le hp)
    (Q.average_measurable x).stronglyMeasurable hg hgn hsec
  refine ⟨h.1,h.2.trans_eq ?_⟩
  unfold g κ
  rw [integral_add ((decay_integrable Q.hW.1).mul_const _)
    ((time_decay_integrable Q.hW.1).mul_const _), integral_mul_const, integral_mul_const,
    decay_integral Q.hW.1, time_decay_integral Q.hW.1]

end

end SigmaModel.EuclidPair

