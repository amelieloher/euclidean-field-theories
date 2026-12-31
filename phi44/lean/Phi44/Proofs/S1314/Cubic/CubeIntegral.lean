module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The unit cube integral in Lemma 13.10

Evaluate the Schwinger parameter integral at paper line 4866.
-/

open MeasureTheory Set
open scoped BigOperators Interval

namespace Phi44.Proofs

private theorem inv_sum_sq_le_prod (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i) :
    (∑ i, t i)⁻¹ ^ 2 ≤ ∏ i, t i ^ (-(2 / 3) : ℝ) := by
  let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hm := Real.geom_mean_le_arith_mean_weighted Finset.univ w t
    (fun _ _ ↦ by norm_num [w]) (by norm_num [w]) (fun i _ ↦ (ht i).le)
  simp only [w, ← Finset.mul_sum] at hm
  have hp : 0 < ∏ i, t i ^ ((1 / 3) : ℝ) :=
    Finset.prod_pos (fun i _ ↦ Real.rpow_pos_of_pos (ht i) _)
  have hp' : (∏ i, t i ^ ((1 / 3) : ℝ)) ≤ ∑ i, t i := by
    exact hm.trans (by linarith)
  calc
    (∑ i, t i)⁻¹ ^ 2 ≤ (∏ i, t i ^ ((1 / 3) : ℝ))⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hp.le.trans hp')) (inv_anti₀ hp hp') _
    _ = ∏ i, t i ^ (-(2 / 3) : ℝ) := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Real.rpow_neg (ht i).le, ← Real.rpow_natCast, ← Real.rpow_mul (ht i).le]
      norm_num

/-- The parameter integral of (e.I0), paper line 4866, is finite. -/
private theorem integrable_unitCube_kernel :
    IntegrableOn (fun t : Fin 3 → ℝ ↦ (∑ i, t i)⁻¹ ^ 2)
      (Set.pi univ (fun _ ↦ Icc 0 1)) volume := by
  let μ : Fin 3 → Measure ℝ := fun _ ↦ volume
  have heq : volume.restrict (Set.pi univ (fun _ : Fin 3 ↦ Icc (0 : ℝ) 1)) =
      (Measure.pi μ).restrict (Set.pi univ (fun _ ↦ Ioo 0 1)) :=
    (Measure.restrict_congr_set (Measure.pi_Ioo_ae_eq_pi_Icc (μ := μ) (s := univ)
      (f := fun _ ↦ 0) (g := fun _ ↦ 1))).symm
  rw [IntegrableOn, heq, Measure.restrict_pi_pi]
  have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-(2 / 3) : ℝ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  refine (Integrable.fintype_prod (f := fun (_ : Fin 3) x ↦ x ^ (-(2 / 3) : ℝ))
    (fun _ ↦ h1)).mono' (by measurability) ?_
  rw [← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact inv_sum_sq_le_prod t fun i ↦
    ((Set.mem_pi.mp ht) i (Set.mem_univ _)).1

private noncomputable abbrev unitSeg : Measure ℝ := volume.restrict (Icc 0 1)

private noncomputable abbrev unitProduct (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ unitSeg

private theorem sumProd_integrable {n : ℕ} (f : ℝ → ℝ)
    (h : Integrable (fun t : Fin (n + 1) → ℝ ↦ f (∑ i, t i)) (unitProduct (n + 1))) :
    Integrable (fun xy : ℝ × (Fin n → ℝ) ↦ f (xy.1 + ∑ i, xy.2 i))
      (unitSeg.prod (unitProduct n)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ unitSeg) 0).symm e
  have hh := he.integrable_comp_emb e.symm.measurableEmbedding |>.mpr h
  simpa only [e, Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ] using hh

private theorem integralSum_sum_succ {n : ℕ} (f : ℝ → ℝ)
    (h : Integrable (fun t : Fin (n + 1) → ℝ ↦ f (∑ i, t i)) (unitProduct (n + 1))) :
    (∫ t : Fin (n + 1) → ℝ, f (∑ i, t i) ∂unitProduct (n + 1)) =
      ∫ x, ∫ t : Fin n → ℝ, f (x + ∑ i, t i) ∂unitProduct n ∂unitSeg := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ unitSeg) 0).symm e
  rw [← he.integral_comp']
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
  exact integral_prod _ (sumProd_integrable f h)

private theorem integralSum_sum_one (f : ℝ → ℝ) :
    (∫ t : Fin 1 → ℝ, f (∑ i, t i) ∂unitProduct 1) = ∫ x, f x ∂unitSeg := by
  have h := (measurePreserving_funUnique unitSeg (Fin 1)).integral_comp' f
  have hdefault : (default : Fin 1) = 0 := Subsingleton.elim _ _
  simp only [MeasurableEquiv.funUnique_apply, hdefault] at h
  simp only [Fin.sum_univ_one]
  exact h

private theorem integralSum_as_interval (f : ℝ → ℝ) :
    (∫ x, f x ∂unitSeg) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]

private theorem unitInterval_inv_sq (c : ℝ) (hc : 0 < c) :
    (∫ x, (c + x)⁻¹ ^ 2 ∂unitSeg) = c⁻¹ - (1 + c)⁻¹ := by
  have h0 : (0 : ℝ) ∉ [[c, 1 + c]] := by
    rw [uIcc_of_le (by linarith)]
    exact fun h ↦ hc.not_ge h.1
  simp only [integralSum_as_interval, add_comm c]
  rw [intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ x⁻¹ ^ 2), zero_add]
  have hz := integral_zpow (n := -2) (Or.inr ⟨by norm_num, h0⟩)
  norm_num [zpow_neg] at hz
  simpa only [inv_pow, div_neg, div_one, neg_sub, add_comm] using hz

private theorem unitInterval_inv (c : ℝ) (hc : 0 < c) :
    (∫ x, (x + c)⁻¹ ∂unitSeg) = Real.log (1 + c) - Real.log c := by
  rw [integralSum_as_interval, intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ x⁻¹), zero_add,
    integral_inv_of_pos hc (by positivity), Real.log_div (by positivity) hc.ne']

private theorem unitInterval_inv_integrable (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ (x + c)⁻¹) unitSeg := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply (continuous_id.add continuous_const).continuousOn.inv₀
  intro x hx
  exact (add_pos_of_nonneg_of_pos hx.1 hc).ne'

private theorem integralSum_two (a : ℝ) (ha : 0 < a)
    (h : Integrable (fun (t : Fin 2 → ℝ) ↦ (a + ∑ i, t i)⁻¹ ^ 2) (unitProduct 2)) :
    (∫ t : Fin 2 → ℝ, (a + ∑ i, t i)⁻¹ ^ 2 ∂unitProduct 2) =
      2 * Real.log (a + 1) - Real.log a - Real.log (a + 2) := by
  rw [integralSum_sum_succ (fun x ↦ (a + x)⁻¹ ^ 2) h]
  have hinner : ∀ᵐ x ∂unitSeg,
      (∫ t : Fin 1 → ℝ, (a + (x + ∑ i, t i))⁻¹ ^ 2 ∂unitProduct 1) =
        (x + a)⁻¹ - (x + (1 + a))⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [integralSum_sum_one (fun b ↦ (a + (x + b))⁻¹ ^ 2)]
    simp_rw [← add_assoc a x]
    rw [unitInterval_inv_sq (a + x) (by linarith [hx.1])]
    congr 2 <;> ring
  rw [integral_congr_ae hinner, integral_sub (unitInterval_inv_integrable a ha)
    (unitInterval_inv_integrable (1 + a) (by positivity)), unitInterval_inv a ha,
    unitInterval_inv (1 + a) (by positivity)]
  have he : 1 + (1 + a) = a + 2 := by ring
  rw [he, add_comm 1 a]
  ring

private theorem unitInterval_log (c : ℝ) :
    (∫ x, Real.log (x + c) ∂unitSeg) =
      (1 + c) * Real.log (1 + c) - c * Real.log c - 1 := by
  rw [integralSum_as_interval, intervalIntegral.integral_comp_add_right, zero_add, integral_log]
  ring

/-- Evaluation of the parameter integral at paper line 4866. -/
public theorem integral_unitCube_kernel :
    (∫ t : Fin 3 → ℝ in Set.pi univ (fun _ ↦ Icc 0 1), (∑ i, t i)⁻¹ ^ 2) =
      3 * Real.log (4 / 3) := by
  have hμ : (volume : Measure (Fin 3 → ℝ)).restrict (Set.pi univ (fun _ ↦ Icc 0 1)) =
      unitProduct 3 := Measure.restrict_pi_pi (μ := fun _ ↦ volume) _
  rw [hμ]
  have h := integrable_unitCube_kernel
  rw [IntegrableOn, hμ] at h
  rw [integralSum_sum_succ (fun x ↦ x⁻¹ ^ 2) h]
  have houter := (sumProd_integrable (fun x ↦ x⁻¹ ^ 2) h).prod_right_ae
  have heq : ∀ᵐ a ∂unitSeg, (∫ t : Fin 2 → ℝ, (a + ∑ i, t i)⁻¹ ^ 2 ∂unitProduct 2) =
      2 * Real.log (a + 1) - Real.log a - Real.log (a + 2) := by
    have hpos : ∀ᵐ a ∂unitSeg, 0 < a := by
      unfold unitSeg
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ha ↦ ha.1
    filter_upwards [houter, hpos] with a ha ha'
    exact integralSum_two a ha' ha
  have hlog (c : ℝ) : Integrable (fun x : ℝ ↦ Real.log (x + c)) unitSeg := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    have hh := (intervalIntegral.intervalIntegrable_log' (a := 0 + c) (b := 1 + c)).comp_add_right c
    simpa only [add_sub_cancel_right] using hh
  have hlog0 : Integrable Real.log unitSeg := by simpa only [add_zero] using hlog 0
  have hlog1 : Integrable (fun x : ℝ ↦ 2 * Real.log (x + 1)) unitSeg :=
    (hlog 1).const_mul 2
  have hsplit := integral_sub (hlog1.sub hlog0) (hlog 2)
  simp only [Pi.sub_apply] at hsplit
  rw [integral_congr_ae heq, hsplit, integral_sub hlog1 hlog0, integral_const_mul]
  have h0 : (∫ x, Real.log x ∂unitSeg) = -1 := by
    simpa only [add_zero, Real.log_one, Real.log_zero, mul_zero, sub_zero, zero_sub]
      using unitInterval_log 0
  rw [unitInterval_log, h0, unitInterval_log]
  have h4 : Real.log 4 = 2 * Real.log 2 :=
    calc
      Real.log 4 = Real.log (2 * 2) := by norm_num
      _ = Real.log 2 + Real.log 2 := Real.log_mul (by norm_num) (by norm_num)
      _ = _ := by ring
  norm_num [Real.log_div, h4]
  ring

end Phi44.Proofs
