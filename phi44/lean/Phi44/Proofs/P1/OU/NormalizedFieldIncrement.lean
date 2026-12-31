module

public import Phi44.Defs.S12.WeakCalculus
import Phi44.Proofs.P1.OU.NormalizedIncrement
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integrated increment of two normalized response gradients

The normalized comparison in paper line 4965 uses the norm of the
Euclidean site vector in L² of the field law.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {ι κ : Type*} [Fintype κ] {μ : Measure (ι → ℝ)}

private theorem ou_vector_Lp_data (u : (ι → ℝ) → κ → ℂ)
    (hu : ∀ i, MemLp (fun φ => u φ i) 2 μ) :
    ∃ U : Lp (EuclideanSpace ℂ κ) 2 μ,
      (∀ᵐ φ ∂μ, ∀ i, U φ i = u φ i) ∧ ‖U‖ ^ 2 = (sqNormField μ u).toReal := by
  let f := fun φ => (WithLp.toLp 2 (u φ) : EuclideanSpace ℂ κ)
  have hf : MemLp f 2 μ := MemLp.of_eval_piLp hu
  refine ⟨hf.toLp f, hf.coeFn_toLp.mono fun _ h i => congrArg (fun z : EuclideanSpace ℂ κ => z i) h, ?_⟩
  rw [Lp.norm_toLp, ← ENNReal.toReal_pow]
  congr 1
  unfold sqNormField
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num only [ENNReal.coe_ofNat, div_mul_cancel₀ (1 : ℝ) (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  apply lintegral_congr
  intro φ
  simp only [ENNReal.rpow_two]
  apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
  rw [ENNReal.toReal_sum (f := fun i : κ => ‖u φ i‖ₑ ^ 2)
    (fun _ _ => ENNReal.pow_ne_top (by simp))]
  simp only [ENNReal.toReal_pow, toReal_enorm, f, EuclideanSpace.norm_sq_eq]

private theorem ou_vector_Lp_sq_of_ae (U : Lp (EuclideanSpace ℂ κ) 2 μ)
    (u : (ι → ℝ) → κ → ℂ) (hU : ∀ᵐ φ ∂μ, ∀ i, U φ i = u φ i)
    (hu : ∀ i, MemLp (fun φ => u φ i) 2 μ) :
    ‖U‖ ^ 2 = (sqNormField μ u).toReal := by
  obtain ⟨V, hV, hNorm⟩ := ou_vector_Lp_data u hu
  have he : U = V := by
    apply Lp.ext
    filter_upwards [hU, hV] with φ hφ hk
    ext i
    exact (hφ i).trans (hk i).symm
  exact he ▸ hNorm

/-- The comparison (e.increment) and the upper bound on the smaller
gradient energy control the normalized increment. -/
public theorem ou_normalized_field_increment (u v : (ι → ℝ) → κ → ℂ)
    (hu : ∀ i, MemLp (fun φ => u φ i) 2 μ) (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ)
    {a b : ℝ} (hb : 1 ≤ b) (hba : b ≤ a)
    (hDiff : sqNormField μ (fun φ i => u φ i - v φ i) ≤ ENNReal.ofReal (a - b))
    (hV : (sqNormField μ v).toReal ≤ b) :
    (sqNormField μ (fun φ i => u φ i / (a : ℂ) - v φ i / (b : ℂ))).toReal ≤ 4 * (a - b) := by
  obtain ⟨U, hU, _⟩ := ou_vector_Lp_data u hu
  obtain ⟨V, hV', hnV⟩ := ou_vector_Lp_data v hv
  have hsub : ‖U - V‖ ^ 2 = (sqNormField μ (fun φ i => u φ i - v φ i)).toReal := by
    apply ou_vector_Lp_sq_of_ae _ _ _ (fun i => (hu i).sub (hv i))
    filter_upwards [Lp.coeFn_sub U V, hU, hV'] with φ hd hφ hk i
    rw [hd, Pi.sub_apply, PiLp.sub_apply, hφ, hk, Pi.sub_apply]
  have hnDiff : ‖U - V‖ ^ 2 ≤ a - b := by
    rw [hsub]
    simpa only [ENNReal.toReal_ofReal (sub_nonneg.mpr hba)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hDiff
  have h := ou_normalized_increment_sq_le U V hb hba hnDiff (hnV.trans_le hV)
  have he : ‖a⁻¹ • U - b⁻¹ • V‖ ^ 2 =
      (sqNormField μ (fun φ i => u φ i / (a : ℂ) - v φ i / (b : ℂ))).toReal := by
    refine ou_vector_Lp_sq_of_ae _ _ ?_ (fun i => ?_)
    swap
    · simp only [div_eq_mul_inv]
      exact ((hu i).mul_const _).sub ((hv i).mul_const _)
    filter_upwards [Lp.coeFn_sub (a⁻¹ • U) (b⁻¹ • V), Lp.coeFn_smul a⁻¹ U,
      Lp.coeFn_smul b⁻¹ V, hU, hV'] with φ hd ha hb hφ hk i
    rw [hd, Pi.sub_apply, ha, hb, Pi.smul_apply, Pi.smul_apply, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.smul_apply, hφ, hk]
    simp only [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  exact he ▸ h

end Phi44.Proofs
