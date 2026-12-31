module

public import Phi44.Proofs.P1.OU.BackwardHeatVariance
public import Phi44.Proofs.P1.OU.ContinuumGreenSpectrum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The spectral heat profile on the whole time axis

Finite backward heat sums are square integrable jointly in time and
frequency on an annulus. Their energy is invariant under translation
of the observation times.
-/

open Filter MeasureTheory Set Topology
open scoped FourierTransform

namespace Phi44.Proofs

/-- At each frequency the backward profile is the sum of the active
observation coefficients. -/
@[expose] public noncomputable def ouSpectralHeat
    {ι : Type*} (J : Finset ι) (κ : ℝ) (t : ι → ℝ) (C : ι → SchwartzMap Space ℂ)
    (s : ℝ) (p : Space) : ℂ :=
  ∑ j ∈ J, (ouBackwardHeatCoeff (κ * ouHeatSymbol4 p) (t j) s : ℂ) * C j p

/-- The energy of a fixed-frequency backward profile is integrable
and bounded by its diagonal energy times the number of observations. -/
public theorem ou_spectral_heat_at_frequency {ι : Type*} (J : Finset ι)
    {d : ℝ} (hd : 0 < d) (t : ι → ℝ) (c : ι → ℂ) :
    let E := fun s => ‖∑ j ∈ J, (ouBackwardHeatCoeff d (t j) s : ℂ) * c j‖ ^ 2
    Integrable E ∧ (∫ s, E s) ≤ (J.card : ℝ) * ∑ j ∈ J, ‖c j‖ ^ 2 / (2 * d) := by
  intro E
  let G := fun s => (J.card : ℝ) * ∑ j ∈ J, ‖c j‖ ^ 2 * ouBackwardHeatCoeff d (t j) s ^ 2
  have hC (j : ι) : Integrable (fun s => ouBackwardHeatCoeff d (t j) s ^ 2) := by
    simpa only [pow_two] using (ou_backward_heat_pair_integral hd (t j) (t j)).1
  have hi : Integrable G := (integrable_finsetSum J (fun j _ => (hC j).const_mul _)).const_mul _
  have hme (j : ι) : Measurable (ouBackwardHeatCoeff d (t j)) := by
    unfold ouBackwardHeatCoeff
    exact Measurable.ite measurableSet_Iio
      ((Real.continuous_exp.comp ((continuous_const.sub continuous_id).const_mul (-d))).measurable) measurable_const
  have he : Measurable E :=
    (Finset.measurable_sum J fun j _ =>
      (Complex.continuous_ofReal.measurable.comp (hme j)).mul_const (c j)).norm.pow_const _
  have hG (s : ℝ) : E s ≤ G s := by
    unfold E G
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) J (fun _ => 1)
      (fun j => ‖(ouBackwardHeatCoeff d (t j) s : ℂ) * c j‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    refine h.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have hEi : Integrable E := hi.mono' he.aestronglyMeasurable
    (Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hG s)
  refine ⟨hEi, (integral_mono hEi hi hG).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hC j).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (ou_backward_heat_pair_integral hd (t j) (t j)).2
  rw [sub_self, abs_zero, mul_zero, Real.exp_zero] at h
  simp only [pow_two] at *
  rw [integral_const_mul, h]
  ring

/-- Joint integrability on the annulus allows interchange of the
time and frequency energy integrals. -/
public theorem ou_spectral_heat_energy_integrable {ι : Type*} (J : Finset ι)
    {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) (t : ι → ℝ) (C : ι → SchwartzMap Space ℂ)
    (hSupport : ∀ j ∈ J, ∀ p, C j p ≠ 0 → b ≤ ouHeatSymbol4 p) :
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
  have hzero (p : Space) (hp : ¬b ≤ ouHeatSymbol4 p) (s : ℝ) : H (p, s) = 0 := by
    have hz (j : ι) (hj : j ∈ J) : C j p = 0 := by
      by_contra hn
      exact hp (hSupport j hj p hn)
    have hsum : (∑ j ∈ J, (ouBackwardHeatCoeff (κ * ouHeatSymbol4 p) (t j) s : ℂ) * C j p) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hz j hj, mul_zero]
    simp [H, ouSpectralHeat, hsum]
  have hI : Integrable H (volume.prod volume) := by
    refine (integrable_prod_iff hH.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun p => ?_, ?_⟩
    · by_cases hp : b ≤ ouHeatSymbol4 p
      · exact (ou_spectral_heat_at_frequency J (mul_pos hκ (hb.trans_le hp)) t (fun j => C j p)).1
      · exact (integrable_zero ℝ ℝ volume).congr (Eventually.of_forall fun s => (hzero p hp s).symm)
    · let D := fun p => (J.card : ℝ) * ∑ j ∈ J, ‖C j p‖ ^ 2 / (2 * (κ * b))
      have hDi : Integrable D :=
        (integrable_finsetSum J fun j _ => ((memLp_two_iff_integrable_sq_norm
          (C j).continuous.aestronglyMeasurable).mp ((C j).memLp 2)).div_const _).const_mul _
      refine hDi.mono' hH.stronglyMeasurable.aestronglyMeasurable.norm.integral_prod_right'
        (Eventually.of_forall fun p => ?_)
      have he (s : ℝ) : ‖H (p, s)‖ = H (p, s) := Real.norm_of_nonneg (sq_nonneg _)
      simp only [he]
      rw [Real.norm_of_nonneg (integral_nonneg fun s => sq_nonneg _)]
      by_cases hp : b ≤ ouHeatSymbol4 p
      · refine (ou_spectral_heat_at_frequency J (mul_pos hκ (hb.trans_le hp)) t (fun j => C j p)).2.trans ?_
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum fun j _ => ?_
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hκ.le) (by norm_num))
      · rw [show (fun s => H (p, s)) = fun _ => 0 from funext (hzero p hp), integral_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (by positivity))
  exact hI.swap

/-- Translating all observation times and the running time by the
same amount preserves the profile. -/
public theorem ou_spectral_heat_time_translate {ι : Type*} (J : Finset ι)
    (κ : ℝ) (t : ι → ℝ) (C : ι → SchwartzMap Space ℂ) (s h : ℝ) (p : Space) :
    ouSpectralHeat J κ (fun j => t j + h) C (s + h) p = ouSpectralHeat J κ t C s p := by
  unfold ouSpectralHeat
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ouBackwardHeatCoeff, add_lt_add_iff_right, add_sub_add_right_eq_sub]

end Phi44.Proofs
