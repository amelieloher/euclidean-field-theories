module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Expectations of the three pieces of the join

Independence for the outer pieces and Cauchy--Schwarz on the failure event in
the proof of Lemma 9.8.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [SigmaFinite μ]

omit [SigmaFinite μ] in
theorem concentration_weighted_integrable {D A : Z × Ω → ℝ} (hD : Measurable D)
    (hA : Measurable A) {K : Set Z} (hK : MeasurableSet K) (hvol : μ K < ⊤)
    {L M : ℝ} (hL : 0 ≤ L) (hD0 : ∀ p, 0 ≤ D p) (hD1 : ∀ p, D p ≤ L)
    (hsupp : ∀ z ω, z ∉ K → D (z, ω) = 0)
    (hIA : ∀ z, Integrable (fun ω => A (z, ω)) P)
    (hM : ∀ z, (∫ ω, |A (z, ω)| ∂P) ≤ M) :
    Integrable (fun p => D p * A p) (μ.prod P) := by
  have hm := (hD.mul hA).aestronglyMeasurable (μ := μ.prod P)
  apply (integrable_prod_iff hm).mpr
  have hz (z : Z) : Integrable (fun ω => D (z, ω) * A (z, ω)) P := by
    refine ((hIA z).norm.const_mul L).mono' ((hD.comp measurable_prodMk_left).mul (hA.comp measurable_prodMk_left)).aestronglyMeasurable ?_
    exact .of_forall fun ω => by
      rw [norm_mul, Real.norm_of_nonneg (hD0 (z, ω))]
      exact mul_le_mul_of_nonneg_right (hD1 _) (norm_nonneg _)
  refine ⟨.of_forall hz, ?_⟩
  let bound := K.indicator (fun _ => L * M)
  have hI : Integrable bound μ := by
    let : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact (integrable_indicator_iff hK).mpr (integrable_const _)
  refine hI.mono' hm.norm.integral_prod_right' ?_
  refine .of_forall fun z => ?_
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  by_cases hk : z ∈ K
  · rw [show bound z = L * M from indicator_of_mem hk _]
    calc
      _ ≤ ∫ ω, L * ‖A (z, ω)‖ ∂P := by
        apply integral_mono (hz z).norm ((hIA z).norm.const_mul L)
        intro ω
        change ‖D (z, ω) * A (z, ω)‖ ≤ L * ‖A (z, ω)‖
        rw [norm_mul, Real.norm_of_nonneg (hD0 (z, ω))]
        exact mul_le_mul_of_nonneg_right (hD1 _) (norm_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hM z) hL
  · rw [show bound z = 0 from indicator_of_notMem hk _]
    change (∫ ω, ‖D (z, ω) * A (z, ω)‖ ∂P) ≤ 0
    simp only [hsupp _ _ hk, zero_mul, norm_zero, integral_zero, le_rfl]

theorem concentration_outer_average {D A : Z × Ω → ℝ} (hD : Measurable D)
    (hDInt : Integrable D (μ.prod P))
    (hDAInt : Integrable (fun p => D p * A p) (μ.prod P))
    (hA : ∀ z, Integrable (fun ω => A (z, ω)) P) {M : ℝ}
    (hmean : ∀ z, (∫ ω, A (z, ω) ∂P) = M)
    (hind : ∀ z, (fun ω => D (z, ω)) ⟂ᵢ[P] (fun ω => A (z, ω)))
    (hnorm : ∀ ω, (∫ z, D (z, ω) ∂μ) = 1) :
    (∫ ω, ∫ z, D (z, ω) * A (z, ω) ∂μ ∂P) = M := by
  rw [← integral_prod_symm _ hDAInt, integral_prod _ hDAInt]
  have hEq z := (hind z).integral_mul_eq_mul_integral
    (hD.comp measurable_prodMk_left).aestronglyMeasurable (hA z).aestronglyMeasurable
  simp_rw [Pi.mul_apply, hmean] at hEq
  simp_rw [hEq, integral_mul_const, ← integral_prod _ hDInt, integral_prod_symm _ hDInt,
    hnorm, integral_const, probReal_univ, one_smul, one_mul]

theorem concentration_failure_cs {A : Ω → ℝ} (hA : MemLp A 2 P)
    {F : Set Ω} (hF : MeasurableSet F) :
    (∫ ω in F, |A ω| ∂P) ≤ Real.sqrt (P.real F) * Real.sqrt (∫ ω, A ω ^ 2 ∂P) := by
  let f : Ω → ℝ := F.indicator 1
  have hf : MemLp f 2 P := (memLp_const (1 : ℝ)).indicator hF
  have hf0 : ∀ ω, 0 ≤ f ω := fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hf1 : ∀ ω, f ω ^ (2 : ℝ) = f ω := by
    intro ω
    by_cases hw : ω ∈ F <;> simp [f, hw]
  have hfint : (∫ ω, f ω ∂P) = P.real F := by
    rw [show f = F.indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator hF,
      setIntegral_const, smul_eq_mul, mul_one]
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff]) (.of_forall hf0) (.of_forall fun ω => abs_nonneg (A ω))
    (by simpa only [ENNReal.ofReal_ofNat] using hf)
    (by
      rw [ENNReal.ofReal_ofNat]
      change MemLp |A| 2 P
      exact hA.abs)
  simp_rw [hf1, hfint, ← Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] at hh
  have hEq : (fun ω => f ω * |A ω|) = F.indicator (fun ω => |A ω|) := by
    funext ω
    by_cases hw : ω ∈ F <;> simp [f, hw]
  rwa [hEq, integral_indicator hF] at hh

end KPZ
