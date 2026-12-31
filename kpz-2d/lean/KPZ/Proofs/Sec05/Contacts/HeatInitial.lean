module

public import KPZ.Proofs.Sec05.Contacts.HeatConvolution
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import KPZ.Proofs.Common.GaussianKernels

/-!
# Continuity of the heat comparison kernel at the initial slice

The scaling of the Gaussian convolution reduces convergence at the initial
slice to dominated convergence against a fixed product Gaussian of mass one.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace KPZ.Contacts

variable {J : Type*} [Fintype J]

private noncomputable def freeDensity (α : J → ℝ) (t : ℝ) (x : J → Plane) : ℝ :=
  ∏ j, heatKernel (2 * α j * t) (x j)

private theorem freeDensity_nonneg {α : J → ℝ} (hα : ∀ j, 0 < α j)
    {t : ℝ} (ht : 0 < t) (x : J → Plane) :
    0 ≤ freeDensity α t x := by
  apply Finset.prod_nonneg
  intro j _
  unfold heatKernel
  have := hα j
  positivity

private theorem freeDensity_continuous (α : J → ℝ) (t : ℝ) :
    Continuous (freeDensity α t) := by
  unfold freeDensity heatKernel
  exact continuous_finsetProd _ (fun j _ => by fun_prop)

private theorem freeDensity_integrable {α : J → ℝ} (hα : ∀ j, 0 < α j)
    {t : ℝ} (ht : 0 < t) : Integrable (freeDensity α t) := by
  apply Integrable.fintype_prod
  intro j
  have hj : 0 < 2 * α j * t := by have := hα j; positivity
  exact KPZ.integrable_heatKernel hj

private theorem integral_freeDensity {α : J → ℝ} (hα : ∀ j, 0 < α j)
    {t : ℝ} (ht : 0 < t) : ∫ x, freeDensity α t x = 1 := by
  unfold freeDensity
  rw [integral_fintype_prod_volume_eq_prod (fun j => heatKernel (2 * α j * t))]
  apply Finset.prod_eq_one
  intro j _
  have := hα j
  exact KPZ.integral_heatKernel (by positivity)

private theorem freeDensity_scale {α : J → ℝ} (hα : ∀ j, 0 < α j)
    {t : ℝ} (ht : 0 < t) (x : J → Plane) :
    freeDensity α t (Real.sqrt t • x) = (t ^ Fintype.card J)⁻¹ * freeDensity α 1 x := by
  unfold freeDensity
  have hconst : (t ^ Fintype.card J)⁻¹ = ∏ _j : J, t⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, inv_pow]
  rw [hconst, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hj := hα j
  simp only [Pi.smul_apply, heatKernel, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t),
    mul_pow, Real.sq_sqrt ht.le, mul_one]
  rw [show -(t * ‖x j‖ ^ 2) / (2 * (2 * α j * t)) = -‖x j‖ ^ 2 / (2 * (2 * α j)) by
    field_simp [ht.ne', hj.ne']]
  field_simp [ht.ne', hj.ne', Real.pi_ne_zero]

private theorem freeDensity_even (α : J → ℝ) (t : ℝ) (x : J → Plane) :
    freeDensity α t (-x) = freeDensity α t x := by
  simp only [freeDensity, Pi.neg_apply, heatKernel, norm_neg]

private theorem freeFlow_scale {α : J → ℝ} (hα : ∀ j, 0 < α j)
    {t : ℝ} (ht : 0 < t) (g : (J → Plane) → ℝ) (x : J → Plane) :
    (∫ y, freeDensity α t (x - y) * g y) =
      ∫ y, freeDensity α 1 y * g (x + Real.sqrt t • y) := by
  have h := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (J → Plane)))
    (fun z => freeDensity α t z * g (x + z)) (Real.sqrt t) (hR := Real.sqrt_nonneg t)
  have hdim : Module.finrank ℝ (J → Plane) = 2 * Fintype.card J := by
    simp [Module.finrank_pi_fintype, Plane, mul_comm]
  rw [hdim, pow_mul, Real.sq_sqrt ht.le] at h
  simp_rw [freeDensity_scale hα ht, mul_assoc, integral_const_mul, smul_eq_mul] at h
  refine Eq.trans ?_ ((mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ht.ne'))) h).symm
  rw [← integral_add_left_eq_self _ x]
  simp only [sub_add_eq_sub_sub, sub_self, zero_sub, freeDensity_even]

private theorem scaledHeatIntegral_continuous {α : J → ℝ} (hα : ∀ j, 0 < α j)
    {g : (J → Plane) → ℝ} (hg : Continuous g) (hgb : ∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) :
    Continuous (fun p : ℝ × (J → Plane) => ∫ y, freeDensity α 1 y *
      g (p.2 + Real.sqrt p.1 • y)) := by
  obtain ⟨M, hM⟩ := hgb
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply continuousAt_of_dominated (bound := fun y => freeDensity α 1 y * M)
  · refine Eventually.of_forall fun q => ?_
    have hc : Continuous (fun y : J → Plane => g (q.2 + Real.sqrt q.1 • y)) := by fun_prop
    exact ((freeDensity_continuous α 1).mul hc).aestronglyMeasurable
  · exact Eventually.of_forall fun q => ae_of_all _ fun y => by
      rw [norm_mul, Real.norm_of_nonneg (freeDensity_nonneg hα (by norm_num) _)]
      exact mul_le_mul_of_nonneg_left (hM _) (freeDensity_nonneg hα (by norm_num) _)
  · exact (freeDensity_integrable hα (by norm_num)).mul_const M
  · exact ae_of_all _ fun y => (continuous_const.mul
      (hg.comp (continuous_snd.add ((Real.continuous_sqrt.comp continuous_fst).smul
        continuous_const)))).continuousAt

/-- Adding the initial slice makes the convolution continuous at all nonnegative times.
Its initial value is the source data multiplied by the product cutoff. -/
public theorem contactHeatConvolution_withInitial_continuous
    {α : J → ℝ} (hα : ∀ j, 0 < α j) (C : ℝ)
    {K : Set (J → Plane)} (hK : IsCompact K)
    {g : (J → Plane) → ℝ} (hg : Continuous g) (hgs : ∀ y ∉ K, g y = 0) :
    ContinuousOn (fun p : ℝ × (J → Plane) =>
      if 0 < p.1 then contactHeatConvolution α C K g p
      else (∏ j, contactHeatCutoff (p.2 j)) * g p.2) (Ici 0 ×ˢ univ) := by
  have hgb : ∃ M : ℝ, ∀ y, ‖g y‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max M 0, fun y => ?_⟩
    by_cases hy : y ∈ K
    · exact (hM y hy).trans (le_max_left _ _)
    · rw [hgs y hy, norm_zero]
      exact le_max_right _ _
  let A (p : ℝ × (J → Plane)) := ∏ j, Real.exp (-(α j * C) * p.1) * contactHeatCutoff (p.2 j)
  have hA : Continuous A := continuous_finsetProd _ fun j _ =>
    (by fun_prop : Continuous (fun p : ℝ × (J → Plane) =>
      Real.exp (-(α j * C) * p.1))).mul
      (contactHeatCutoff_smooth.continuous.comp ((continuous_apply j).comp continuous_snd))
  apply (hA.mul (scaledHeatIntegral_continuous hα hg hgb)).continuousOn.congr
  intro p hp
  change (if 0 < p.1 then contactHeatConvolution α C K g p
    else (∏ j, contactHeatCutoff (p.2 j)) * g p.2) =
    A p * ∫ y, freeDensity α 1 y * g (p.2 + Real.sqrt p.1 • y)
  rcases eq_or_lt_of_le hp.1 with hzero | ht
  · have hh : p.1 = 0 := hzero.symm
    rw [hh, ite_eq_right (not_lt_of_ge le_rfl)]
    simp only [A, hh, mul_zero, Real.exp_zero, one_mul, Real.sqrt_zero, zero_smul, add_zero,
      integral_mul_const, integral_freeDensity hα (by norm_num : (0 : ℝ) < 1)]
  · rw [ite_eq_left ht]
    have hsplit : contactHeatConvolution α C K g p =
        A p * ∫ y, freeDensity α p.1 (p.2 - y) * g y := by
      have hprod (y : J → Plane) : contactHeatProduct α C p.1 p.2 y =
          A p * freeDensity α p.1 (p.2 - y) := by
        unfold contactHeatProduct contactHeatFactor A freeDensity
        simp only [Pi.sub_apply, ← mul_assoc, Finset.prod_mul_distrib]
      simp_rw [contactHeatConvolution, hprod, mul_assoc, integral_const_mul]
      congr 1
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [hgs y hy, mul_zero]
    rw [hsplit, freeFlow_scale hα ht]

end KPZ.Contacts
