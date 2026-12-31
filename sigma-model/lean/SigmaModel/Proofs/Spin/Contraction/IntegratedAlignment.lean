module

public import SigmaModel.Proofs.Spin.Contraction.Alignment
public import SigmaModel.Proofs.Spin.Contraction.ProductMoments
public import SigmaModel.Proofs.Spin.Contraction.HarmonicBounds

/-!
# Alignment coefficient estimate

L3450–L3454. Compare the projection on the input pole with the fixed
output pole and take the prescribed size and displacement moments.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory

/-- Alignment costs the longitudinal seminorm and one noise times the full seminorm. -/
theorem integrated_alignment_bound {X : Type*} [MeasurableSpace X] {n l : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ] (e : Sph n) (q : X → Sph n)
    (f : X → Tensor n l) (hf : Integrable f μ) (a c : X → ℝ)
    (ha : ∀ z, 0 ≤ a z) (hc : ∀ z, 0 ≤ c z)
    (ham : AEStronglyMeasurable a μ) (hcm : AEStronglyMeasurable c μ)
    (ha7 : Integrable (fun z => a z ^ 7) μ) (ha11 : Integrable (fun z => a z ^ 11) μ)
    (ha14 : Integrable (fun z => a z ^ 14) μ) (hc2 : Integrable (fun z => c z ^ 2) μ)
    {N N₁ C g K : ℝ} (hN : 0 ≤ N) (hN₁ : 0 ≤ N₁) (hC : 0 ≤ C)
    (hg : 0 < g) (hK : 0 ≤ K)
    (hm7 : ∫ z, a z ^ 7 ∂μ ≤ 2 ^ 7)
    (hm11 : ∫ z, a z ^ 11 ∂μ ≤ 2 ^ 11)
    (hm14 : ∫ z, a z ^ 14 ∂μ ≤ 2 ^ 14)
    (hm2 : ∫ z, c z ^ 2 ∂μ ≤ K * g ^ 2)
    (hf₀ : ∀ z, ‖f z‖ ≤ C * N * a z ^ 7)
    (hf₁ : ∀ z, |inner ℝ (f z) (harmonic l (q z : Amb n))| ≤ C * N₁ * a z ^ 11)
    (hch : ∀ z, ‖harmonic l (e : Amb n) - harmonic l (q z : Amb n)‖ ≤ C * c z) :
    |inner ℝ (harmonic l (e : Amb n)) (∫ z, f z ∂μ)| ≤
      C * 2 ^ 11 * N₁ + C ^ 2 * (K + 1) * 2 ^ 7 * g * N ∧
    |inner ℝ (harmonic l (e : Amb n)) (∫ z, f z ∂μ)| ≤ C * 2 ^ 7 * N := by
  obtain ⟨hprod, hprodB⟩ := pole_size_product μ 7 (A := 1) (by norm_num) hg hK a c
    ha hc ham hcm ha14 hc2 (by simpa using hm14) (by simpa using hm2)
  let H := fun z => C * N₁ * a z ^ 11 + C ^ 2 * N * (c z * a z ^ 7)
  have hHi : Integrable H μ := (ha11.const_mul _).add (hprod.const_mul _)
  have hh (z : X) : |inner ℝ (f z) (harmonic l (q z : Amb n))| +
      ‖f z‖ * ‖harmonic l (e : Amb n) - harmonic l (q z : Amb n)‖ ≤ H z := by
    refine add_le_add (hf₁ z) ?_
    exact (mul_le_mul (hf₀ z) (hch z) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC hN) (pow_nonneg (ha z) _))).trans_eq (by ring)
  have hb := alignment_bound μ e q f hf H hHi (ae_of_all _ hh)
  refine ⟨hb.trans ?_, ?_⟩
  · unfold H
    rw [integral_add (ha11.const_mul _) (hprod.const_mul _),
      integral_const_mul, integral_const_mul]
    have hp := mul_le_mul_of_nonneg_left hprodB (show 0 ≤ C ^ 2 * N by positivity)
    simp only [one_pow, mul_one] at hp
    exact (add_le_add (mul_le_mul_of_nonneg_left hm11 (mul_nonneg hC hN₁)) hp).trans_eq (by ring)
  · refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul (norm_harmonic_le _ _) (norm_integral_le_integral_norm _) (norm_nonneg _)
      zero_le_one).trans ?_
    rw [one_mul]
    refine (integral_mono hf.norm (ha7.const_mul _) hf₀).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hm7 (mul_nonneg hC hN)).trans_eq (by ring)

end SigmaModel.SpinContraction
