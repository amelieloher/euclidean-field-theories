module

public import Phi44Eps.Proofs.S19.Chaos.Middle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The integrals of the majorants

Paper `paper/phi44eps.tex`, lines 8497–8523. The majorants `topProfile`, `midProfile` and the indicator of the unit ball are integrable over `ℝ³`, and the integrals over pairs of momenta scale with the powers of `r` and `R`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.Chaos

private theorem finrank_space : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin

theorem integrable_topProfile : Integrable topProfile := by
  refine (integrable_fun_norm_addHaar volume (f := fun y : ℝ => (2 + y ^ (-(8 / 5) : ℝ)) * Real.exp (-(1 / 4 * y ^ 2)))).2 ?_
  have h1 := (integrableOn_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num) (show (-1 : ℝ) < 2 by norm_num)).const_mul 2
  have h2 := integrableOn_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num) (show (-1 : ℝ) < 2 / 5 by norm_num)
  refine IntegrableOn.congr_fun (h1.add h2) (fun y hy => ?_) measurableSet_Ioi
  have hy0 : (0 : ℝ) < y := hy
  have e1 : y ^ (2 / 5 : ℝ) = y ^ 2 * y ^ (-(8 / 5) : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_add hy0]
    norm_num
  simp only [Pi.add_apply, finrank_space, smul_eq_mul, e1, Real.rpow_two]
  ring_nf

theorem integrable_midProfile : Integrable midProfile := by
  have h1 : IntegrableOn (fun y : ℝ => y ^ (-(7 / 8) : ℝ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have h2 : Integrable (fun q : Space => (Iic (1 : ℝ)).indicator (fun y => y ^ (-(23 / 8) : ℝ)) ‖q‖) := by
    refine (integrable_fun_norm_addHaar volume (f := (Iic (1 : ℝ)).indicator (fun y => y ^ (-(23 / 8) : ℝ)))).2 ?_
    have h3 : IntegrableOn ((Iic (1 : ℝ)).indicator fun y : ℝ => y ^ (-(7 / 8) : ℝ)) (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
      exact h1
    refine h3.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : (0 : ℝ) < y := hy
    simp only [finrank_space, smul_eq_mul, indicator_apply]
    split_ifs
    · rw [← Real.rpow_natCast y (3 - 1), ← Real.rpow_add hy0]
      norm_num
    · rw [mul_zero]
  refine h2.congr (.of_forall fun q => ?_)
  beta_reduce
  by_cases h : ‖q‖ ≤ 1
  · rw [midProfile, indicator_of_mem (mem_closedBall_zero_iff.2 h), indicator_of_mem (mem_Iic.2 h)]
  · rw [midProfile, indicator_of_notMem (fun h' => h (mem_closedBall_zero_iff.1 h')), indicator_of_notMem (fun h' => h (mem_Iic.1 h'))]

/-- The indicator of the unit ball. -/
@[expose] noncomputable def ballProfile (q : Space) : ℝ := (Metric.closedBall (0 : Space) 1).indicator (fun _ => 1) q

theorem integrable_ballProfile : Integrable ballProfile :=
  (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)

/-- The integral of a product function over pairs of scaled momenta. -/
theorem integral_pair {f : Space → ℝ} (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : Space × Space => f (t • p.1) * f (t • p.2)) ∧ ∫ p : Space × Space, f (t • p.1) * f (t • p.2) = (t ^ 6)⁻¹ * (∫ q, f q) ^ 2 := by
  have h1 : Integrable fun q : Space => f (t • q) := hf.comp_smul ht.ne'
  refine ⟨h1.mul_prod h1, ?_⟩
  refine (integral_prod_mul (fun q : Space => f (t • q)) (fun q : Space => f (t • q))).trans ?_
  rw [Measure.integral_comp_smul, finrank_space, abs_of_pos (by positivity), smul_eq_mul]
  field_simp

/-- The integral of the integrand of e.upper.log over the scaled shell (line 8518). -/
theorem integral_shell {α ℓ t : ℝ} (ht : 0 < t) (hi : IntegrableOn (logIntegrand α) (logShell ℓ)) :
    Integrable (fun p : Space × Space => (logShell ℓ).indicator (logIntegrand α) (t • p)) ∧
      ∫ p : Space × Space, (logShell ℓ).indicator (logIntegrand α) (t • p) = (t ^ 6)⁻¹ * ∫ q in logShell ℓ, logIntegrand α q := by
  have hS : MeasurableSet (logShell ℓ) := by
    have h1 : Measurable fun q : Space × Space => max ‖q.1‖ ‖q.2‖ := by fun_prop
    exact (measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)
  have h2 := (integrable_indicator_iff hS).2 hi
  have hH : (volume : Measure (Space × Space)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  refine ⟨h2.comp_smul ht.ne', ?_⟩
  rw [Measure.integral_comp_smul, Module.finrank_prod, finrank_space, abs_of_pos (by positivity), smul_eq_mul, integral_indicator hS]

theorem logIntegrand_smul {α t : ℝ} (ht : 0 < t) (p : Space × Space) : logIntegrand α p = t ^ (4 * α) * logIntegrand α (t • p) := by
  have e (q : Space) : ‖t • q‖ ^ α = t ^ α * ‖q‖ ^ α := by rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg q)]
  have e3 : -(t • p).1 - (t • p).2 = t • (-p.1 - p.2) := by rw [Prod.smul_fst, Prod.smul_snd, smul_sub, smul_neg]
  have ht' := Real.rpow_pos_of_pos ht α
  rw [logIntegrand, logIntegrand, e3, Prod.smul_fst, Prod.smul_snd, e, e, e, mul_comm 4 α, Real.rpow_mul ht.le, show (t ^ α) ^ (4 : ℝ) = (t ^ α) ^ 4 by exact_mod_cast Real.rpow_natCast (t ^ α) 4, ← mul_add, ← mul_add]
  rw [show t ^ α * ‖p.1‖ ^ α * (t ^ α * ‖p.2‖ ^ α) * (t ^ α * (‖p.1‖ ^ α + ‖p.2‖ ^ α + ‖-p.1 - p.2‖ ^ α)) ^ 2 =
    (t ^ α) ^ 4 * (‖p.1‖ ^ α * ‖p.2‖ ^ α * (‖p.1‖ ^ α + ‖p.2‖ ^ α + ‖-p.1 - p.2‖ ^ α) ^ 2) by ring]
  generalize ‖p.1‖ ^ α * ‖p.2‖ ^ α * (‖p.1‖ ^ α + ‖p.2‖ ^ α + ‖-p.1 - p.2‖ ^ α) ^ 2 = D
  rw [mul_one_div, div_mul_cancel_left₀ (pow_pos ht' 4).ne', one_div]

theorem logIntegrand_nonneg (α : ℝ) (p : Space × Space) : 0 ≤ logIntegrand α p := by
  unfold logIntegrand
  positivity

theorem topProfile_nonneg (q : Space) : 0 ≤ topProfile q := by
  unfold topProfile
  positivity

theorem midProfile_nonneg (q : Space) : 0 ≤ midProfile q := indicator_nonneg (fun q _ => Real.rpow_nonneg (norm_nonneg q) _) q

theorem ballProfile_nonneg (q : Space) : 0 ≤ ballProfile q := indicator_nonneg (fun _ _ => zero_le_one) q

/-- Almost all pairs have no zero component. -/
theorem ae_ne_zero : ∀ᵐ p : Space × Space, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  have h : ∀ᵐ q : Space, q ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

end Phi44Eps.Proofs.Chaos
