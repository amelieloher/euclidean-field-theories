module

public import Phi44.Proofs.P1.OU.SpectralHeatProfile
import Phi44.Proofs.P1.OU.TestGreenKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Frequency energy with no lower support cutoff

In dimension four the inverse-square symbol is locally integrable.
This controls the backward heat energy of every finite collection of
Schwartz coefficients, including those supported near zero.
-/

open Filter MeasureTheory Set Topology

namespace Phi44.Proofs

/-- The inverse Laplacian Fourier norm of a Schwartz coefficient is
finite in four dimensions. -/
public theorem ou_spectral_inverse_symbol_integrable (F : SchwartzMap Space ℂ) :
    Integrable (fun p => ‖F p‖ ^ 2 / ouHeatSymbol4 p) := by
  let A := SchwartzMap.seminorm ℝ 0 0 F
  have hF : Integrable (fun p => ‖F p‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm F.continuous.aestronglyMeasurable).mp (F.memLp 2)
  have he (p : Space) : |‖F p‖ ^ 2| ≤ A ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (SchwartzMap.norm_le_seminorm ℝ F p) 2
  have hi := (ou_test_green_kernel_le hF zero_lt_one (Eventually.of_forall he) 0).1
  refine (hi.const_mul ((2 * Real.pi) ^ 2)⁻¹).congr (Eventually.of_forall fun p => ?_)
  change ((2 * Real.pi) ^ 2)⁻¹ * (|‖F p‖ ^ 2| / ‖p - 0‖ ^ 2) = _
  simp only [sub_zero, abs_of_nonneg (sq_nonneg ‖F p‖), ouHeatSymbol4, div_eq_mul_inv, mul_inv]
  ring

/-- The backward heat sum is jointly integrable in time and frequency
without an annulus restriction. -/
public theorem ou_spectral_heat_energy_integrable_all {ι : Type*} (J : Finset ι)
    {κ : ℝ} (hκ : 0 < κ) (t : ι → ℝ) (C : ι → SchwartzMap Space ℂ) :
    Integrable (fun z : ℝ × Space => ‖ouSpectralHeat J κ t C z.1 z.2‖ ^ 2) (volume.prod volume) := by
  let H := fun z : Space × ℝ => ‖ouSpectralHeat J κ t C z.2 z.1‖ ^ 2
  have hC (j : ι) : Measurable (fun z : Space × ℝ =>
      ouBackwardHeatCoeff (κ * ouHeatSymbol4 z.1) (t j) z.2) := by
    unfold ouBackwardHeatCoeff
    refine Measurable.ite (measurable_snd (measurableSet_Iio (a := t j))) ?_ measurable_const
    unfold ouHeatSymbol4
    fun_prop
  have hH : Measurable H := (Finset.measurable_sum J fun j _ =>
    (Complex.continuous_ofReal.measurable.comp (hC j)).mul ((C j).continuous.measurable.comp measurable_fst)).norm.pow_const _
  have hI : Integrable H (volume.prod volume) := by
    refine (integrable_prod_iff hH.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [volume.ae_ne (0 : Space)] with p hp
      have hh : 0 < ouHeatSymbol4 p := by unfold ouHeatSymbol4; positivity
      exact (ou_spectral_heat_at_frequency J (mul_pos hκ hh) t (fun j => C j p)).1
    · let D := fun p => (J.card : ℝ) * ∑ j ∈ J, ((2 * κ)⁻¹ * (‖C j p‖ ^ 2 / ouHeatSymbol4 p))
      have hDi : Integrable D :=
        (integrable_finsetSum J fun j _ => (ou_spectral_inverse_symbol_integrable (C j)).const_mul _).const_mul _
      refine hDi.mono' hH.stronglyMeasurable.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [volume.ae_ne (0 : Space)] with p hp
      have hh : 0 < ouHeatSymbol4 p := by unfold ouHeatSymbol4; positivity
      have he (s : ℝ) : ‖H (p, s)‖ = H (p, s) := Real.norm_of_nonneg (sq_nonneg _)
      simp only [he]
      rw [Real.norm_of_nonneg (integral_nonneg fun s => sq_nonneg _)]
      refine (ou_spectral_heat_at_frequency J (mul_pos hκ hh) t (fun j => C j p)).2.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hκ.ne', hh.ne']
  exact hI.swap

end Phi44.Proofs
