module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Complex.Basic

/-!
# Norm of a bounded Fourier multiplier

The operator norm gives the almost-everywhere bound on the multiplier and
is bounded above by each such bound (paper line 5042).
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Phi44.Proofs.MobLim

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- An almost-everywhere multiplier bound controls the operator norm. -/
public theorem multiplier_opNorm_le (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (a : X → ℂ)
    (hA : ∀ u : Lp ℂ 2 μ, A u =ᵐ[μ] fun p => a p * u p) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ᵐ p ∂μ, ‖a p‖ ≤ C) : ‖A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hA u, ha] with p hp hb
  rw [hp, norm_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- The norm of the multiplier is at most the operator norm almost everywhere. -/
public theorem multiplier_ae_le_opNorm (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (a : X → ℂ)
    (ham : Measurable a) (hA : ∀ u : Lp ℂ 2 μ, A u =ᵐ[μ] fun p => a p * u p) :
    ∀ᵐ p ∂μ, ‖a p‖ ≤ ‖A‖ := by
  have hb (n : ℕ) : ∀ᵐ p ∂μ, ¬‖A‖ + ((n : ℝ) + 1)⁻¹ ≤ ‖a p‖ := by
    let C := ‖A‖ + ((n : ℝ) + 1)⁻¹
    have hC : ‖A‖ < C := lt_add_of_pos_right _ (inv_pos.mpr (by positivity))
    let S := {p | C ≤ ‖a p‖}
    have hSm : MeasurableSet S := measurableSet_le measurable_const ham.norm
    have hSf : μ S ≠ ⊤ := measure_ne_top _ _
    change ∀ᵐ p ∂μ, p ∉ S
    by_contra! h
    have hS : μ S ≠ 0 := fun hzero => h ((ae_iff).2 (by simp only [not_not, ofPred_mem_eq]; exact hzero))
    let u : Lp ℂ 2 μ := indicatorConstLp 2 hSm hSf 1
    have hu : 0 < ‖u‖ := by
      change 0 < ‖indicatorConstLp 2 hSm hSf (1 : ℂ)‖
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hS hSf) _
    have hl : ‖(C : ℂ) • u‖ ≤ 1 * ‖A u‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_smul (C : ℂ) u, hA u,
        indicatorConstLp_coeFn_notMem (p := 2) (c := (1 : ℂ)) (hs := hSm) (hμs := hSf)]
        with p hp hmul hz
      rw [hp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_of_nonneg ((norm_nonneg A).trans hC.le),
        hmul, norm_mul, one_mul]
      by_cases hp' : p ∈ S
      · exact mul_le_mul_of_nonneg_right hp' (norm_nonneg _)
      · rw [show u p = 0 from hz hp', norm_zero, mul_zero, mul_zero]
    rw [norm_smul, Complex.norm_of_nonneg ((norm_nonneg A).trans hC.le), one_mul] at hl
    exact (not_le_of_gt hC) ((mul_le_mul_iff_of_pos_right hu).mp (hl.trans (A.le_opNorm u)))
  filter_upwards [ae_all_iff.2 hb] with p hp
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((‖a p‖ - ‖A‖)⁻¹)
  have hpos : 0 < ‖a p‖ - ‖A‖ := sub_pos.mpr h
  have hinv : ((n : ℝ) + 1)⁻¹ ≤ ‖a p‖ - ‖A‖ := by
    rw [← inv_inv (‖a p‖ - ‖A‖)]
    exact (inv_le_inv₀ (by positivity) (inv_pos.mpr hpos)).2 (by linarith only [hn])
  exact hp n (by linarith only [hinv])

end Phi44.Proofs.MobLim
