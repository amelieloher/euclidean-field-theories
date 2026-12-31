module

public import SigmaModel.Proofs.Euclid.Weighted.Tests
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Dominated smooth core approximation for the nonlinear weak test, P2:L2566. -/

public section

namespace SigmaModel.EuclidWeighted

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology
noncomputable section

/-- Geometrically convergent L² approximations have a common L² majorant and converge
pointwise almost everywhere. -/
theorem dominated_approximation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {v : ℕ → Ω → ℝ}
    (hf : MemLp f 2 μ) (hv : ∀ n, MemLp (v n) 2 μ)
    (herr : ∀ n, eLpNorm (fun z => f z - v n z) 2 μ ≤ (1 / 2 : ℝ≥0∞) ^ n) :
    ∃ G : Ω → ℝ, MemLp G 2 μ ∧
      ∀ᵐ z ∂μ, (∀ n, |v n z| ≤ G z) ∧ 0 ≤ G z ∧
        Tendsto (fun n => v n z) atTop (𝓝 (f z)) := by
  let err := fun n z => ‖f z - v n z‖ₑ ^ (2 : ℕ)
  have hmeas (n : ℕ) : AEMeasurable (err n) μ :=
    ((hf.sub (hv n)).aestronglyMeasurable.enorm.pow_const _)
  have he (n : ℕ) : ∫⁻ z, err n z ∂μ ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    have hh := herr n
    have hnorm := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      (hf.sub (hv n)).aestronglyMeasurable
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at hnorm
    change (∫⁻ z, ‖f z - v n z‖ₑ ^ 2 ∂μ) ≤ _
    change (∫⁻ z, ‖(f - v n) z‖ₑ ^ 2 ∂μ) ≤ _
    refine hnorm.symm.le.trans ((pow_le_pow_left' hh 2).trans ?_)
    rw [pow_two]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  let S := fun z => ∑' n, err n z
  have hS : AEMeasurable S μ := AEMeasurable.tsum hmeas
  have hSint : ∫⁻ z, S z ∂μ < ∞ := by
    rw [show (∫⁻ z, S z ∂μ) = ∑' n, ∫⁻ z, err n z ∂μ from lintegral_tsum hmeas]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum he) ?_
    rw [ENNReal.tsum_geometric]
    norm_num
  have hSae := ae_lt_top' hS hSint.ne
  let g := fun z => Real.sqrt (S z).toReal
  have hgmeas : AEStronglyMeasurable g μ :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable
      (ENNReal.measurable_toReal.comp_aemeasurable hS)).aestronglyMeasurable
  have hgl : eLpNorm g 2 μ < ∞ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hgmeas).2
    have hsq : ∀ᵐ z ∂μ, ‖g z‖ₑ ^ (2 : ℝ) = S z := by
      filter_upwards [hSae] with z hz
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hz.ne]
    simpa only [ENNReal.toReal_ofNat, lintegral_congr_ae hsq] using hSint
  have hg : MemLp g 2 μ := hgl
  refine ⟨fun z => |f z| + g z, hf.norm.add hg, ?_⟩
  filter_upwards [hSae] with z hz
  have hn (n : ℕ) : |f z - v n z| ≤ g z := by
    have he' := ENNReal.le_tsum (f := fun n => err n z) n
    have ht := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hz.ne he') hz.ne).2 he'
    change (‖f z - v n z‖ₑ ^ 2).toReal ≤ _ at ht
    rw [ENNReal.toReal_pow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.norm_eq_abs] at ht
    exact Real.le_sqrt_of_sq_le ht
  refine ⟨fun n => ?_, add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  · calc
      |v n z| = |f z - (f z - v n z)| := by ring_nf
      _ ≤ |f z| + |f z - v n z| := abs_sub _ _
      _ ≤ _ := add_le_add_right (hn n) _
  · have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
    have ht' := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp ht
    have ht'' := Real.continuous_sqrt.continuousAt.tendsto.comp ht'
    have hz' : Tendsto (fun n => |f z - v n z|) atTop (𝓝 0) := by
      convert ht'' using 1
      · funext n
        simp only [Function.comp_apply, err, ENNReal.toReal_pow, toReal_enorm,
          Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
      · simp
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (by simpa [Real.norm_eq_abs, abs_sub_comm] using hz')

end
end SigmaModel.EuclidWeighted
