module

public import SigmaModel.Proofs.Prob.BallPoincare.Convex
public import Mathlib.Probability.Moments.Variance

/-! Pair integral bounds for variance, P2:L3933–3937. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SigmaModel.BallPoincare

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Jensen's inequality bounds variance by the integrated squared pair difference. -/
theorem variance_le_pair_lintegral {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (variance f μ) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2) ∂μ ∂μ := by
  rw [ofReal_variance hf, evariance_eq_lintegral_ofReal]
  refine lintegral_mono fun x => ?_
  have hg : MemLp (fun y => f x - f y) 2 μ := (memLp_const _).sub hf
  have hg1 := hg.integrable (by norm_num)
  have hg2 := hg.integrable_sq
  have hj := Bg.Cell.integral_sq_le hg1 hg2 (by simp)
  have he : (∫ y, f x - f y ∂μ) = f x - ∫ y, f y ∂μ := by
    rw [integral_sub (integrable_const _) (hf.integrable (by norm_num))]
    simp
  rw [he, probReal_univ, one_mul] at hj
  refine (ENNReal.ofReal_le_ofReal hj).trans_eq ?_
  exact ofReal_integral_eq_lintegral_ofReal hg2 (ae_of_all _ fun _ => sq_nonneg _)

/-- A measure domination inequality squared for the pair integral. -/
theorem pair_lintegral_mono {μ ν : Measure X} {K : ℝ≥0∞} (h : μ ≤ K • ν)
    (hK : K ≠ ∞) (F : X → ℝ) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F x - F y) ^ 2) ∂μ ∂μ) ≤
      K ^ 2 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F x - F y) ^ 2) ∂ν ∂ν := by
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F x - F y) ^ 2) ∂(K • ν) ∂(K • ν) := by
      apply lintegral_mono' h
      intro x
      exact lintegral_mono' h le_rfl
    _ = _ := by
      simp only [lintegral_smul_measure, smul_eq_mul]
      rw [lintegral_const_mul' _ _ hK, pow_two, mul_assoc]

/-- Change variables in the pair integral. -/
theorem pair_lintegral_map {μ : Measure X} [SFinite μ] {g : X → Y} (hg : Measurable g)
    {F : Y → ℝ} (hF : Measurable F) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F x - F y) ^ 2) ∂μ.map g ∂μ.map g) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F (g x) - F (g y)) ^ 2) ∂μ ∂μ := by
  have hm : Measurable (fun p : Y × Y => ENNReal.ofReal ((F p.1 - F p.2) ^ 2)) := by
    fun_prop
  rw [lintegral_map (hm.lintegral_prod_right' (ν := μ.map g)) hg]
  refine lintegral_congr fun x => ?_
  exact lintegral_map (by fun_prop) hg

end

end SigmaModel.BallPoincare
