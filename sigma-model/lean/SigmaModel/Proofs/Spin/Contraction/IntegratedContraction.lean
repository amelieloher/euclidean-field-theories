module

public import SigmaModel.Proofs.Spin.Contraction.IntegralEstimates
public import SigmaModel.Proofs.Spin.Contraction.ProductMoments
public import SigmaModel.Proofs.Spin.Contraction.Alignment

/-!
# Integrated contraction bounds

L3460–L3470. The first moments of the residual velocity give the
contraction, the common rotation gives a noise-weighted value term,
and the covariance and exceptional set give polynomially small errors.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory

/-- The vector derivative estimate after integration of its good-event bounds. -/
theorem integrated_tensor_bound {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsProbabilityMeasure μ] (bad : Set X) (hbad : MeasurableSet bad)
    (v f : X → E) (score a : X → ℝ) (hv : Integrable v μ) (hf : Integrable f μ)
    (hs : Integrable score μ) (ha : ∀ z, 0 ≤ a z)
    (ha6 : Integrable (fun z => a z ^ 6) μ) (ha7 : Integrable (fun z => a z ^ 7) μ)
    {A M C g N B R : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hg : 0 ≤ g) (hN : 0 ≤ N)
    (hB : 0 ≤ B) (_hR : 0 ≤ R)
    (hm6 : (∫ z, a z ^ 6 ∂μ) ≤ (2 * A) ^ 6)
    (hm7 : (∫ z, a z ^ 7 ∂μ) ≤ (2 * A) ^ 7)
    (hgood : ∀ z ∉ bad, ‖v z‖ ≤ M * N * a z ^ 6 + C * g * N * a z ^ 7)
    (herr : ∀ z ∈ bad, ‖v z‖ ≤ B * N)
    (hscore : ∀ᵐ z ∂μ, |score z| ≤ R) :
    ‖(∫ z, v z ∂μ) - (∫ z, (score z - ∫ y, score y ∂μ) • f z ∂μ)‖ ≤
      M * N * (2 * A) ^ 6 + C * g * N * (2 * A) ^ 7 +
        B * N * (μ bad).toReal + 2 * R * ∫ z, ‖f z‖ ∂μ := by
  have H := derivative_good_bad_bound μ hbad v f score hv hf hs
    (fun z => M * N * a z ^ 6) (fun z => C * g * N * a z ^ 7)
    (ha6.const_mul _) (ha7.const_mul _) (mul_nonneg hB hN)
    (fun z => mul_nonneg (mul_nonneg hM hN) (pow_nonneg (ha z) _))
    (fun z => mul_nonneg (mul_nonneg (mul_nonneg hC hg) hN) (pow_nonneg (ha z) _))
    hgood herr hscore
  rw [integral_const_mul, integral_const_mul] at H
  exact H.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hm6 (mul_nonneg hM hN))
    (mul_le_mul_of_nonneg_left hm7 (mul_nonneg (mul_nonneg hC hg) hN))) le_rfl) le_rfl)

/-- The longitudinal derivative's mixed moment can be estimated uniformly in the output size. -/
theorem integrated_longitudinal_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (bad : Set X) (hbad : MeasurableSet bad)
    (v f score a c : X → ℝ) (hv : Integrable v μ) (hf : Integrable f μ)
    (hs : Integrable score μ) (ha : ∀ z, 0 ≤ a z) (hc : ∀ z, 0 ≤ c z)
    (ham : AEStronglyMeasurable a μ) (hcm : AEStronglyMeasurable c μ)
    (ha10 : Integrable (fun z => a z ^ 10) μ)
    (ha7 : Integrable (fun z => a z ^ 7) μ)
    (ha12 : Integrable (fun z => a z ^ 12) μ)
    (ha14 : Integrable (fun z => a z ^ 14) μ)
    (hc2 : Integrable (fun z => c z ^ 2) μ)
    {A M C g N N₁ B R K : ℝ}
    (hA : 1 ≤ A) (hM : 0 ≤ M) (hC : 0 ≤ C) (hg : 0 < g)
    (hN : 0 ≤ N) (hN₁ : 0 ≤ N₁) (hB : 0 ≤ B) (hK : 0 ≤ K) (_hR : 0 ≤ R)
    (hm10 : (∫ z, a z ^ 10 ∂μ) ≤ (2 * A) ^ 10)
    (hm7 : (∫ z, a z ^ 7 ∂μ) ≤ (2 * A) ^ 7)
    (hm12 : (∫ z, a z ^ 12 ∂μ) ≤ (2 * A) ^ 12)
    (hm14 : (∫ z, a z ^ 14 ∂μ) ≤ (2 * A) ^ 14)
    (hmc : (∫ z, c z ^ 2 ∂μ) ≤ K * (g * A) ^ 2)
    (hgood : ∀ z ∉ bad, ‖v z‖ ≤ M * N₁ * a z ^ 10 +
      C * N * (g * a z ^ 7 + c z * a z ^ 6 + g * (c z * a z ^ 7)))
    (herr : ∀ z ∈ bad, ‖v z‖ ≤ B * N)
    (hscore : ∀ᵐ z ∂μ, |score z| ≤ R) :
    ‖(∫ z, v z ∂μ) - (∫ z, (score z - ∫ y, score y ∂μ) • f z ∂μ)‖ ≤
      M * N₁ * (2 * A) ^ 10 +
        C * N * (g * (2 * A) ^ 7 + (K + 1) * 2 ^ 6 * g * A ^ 7 +
          g * ((K + 1) * 2 ^ 7 * g * A ^ 8)) +
        B * N * (μ bad).toReal + 2 * R * ∫ z, ‖f z‖ ∂μ := by
  have hA' : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨hprod6, hprod6b⟩ := pole_size_product μ 6 hA' hg hK a c ha hc ham hcm ha12 hc2 hm12 hmc
  obtain ⟨hprod7, hprod7b⟩ := pole_size_product μ 7 hA' hg hK a c ha hc ham hcm ha14 hc2 hm14 hmc
  let G := fun z => g * a z ^ 7 + c z * a z ^ 6 + g * (c z * a z ^ 7)
  have hGi : Integrable G μ := ((ha7.const_mul g).add hprod6).add (hprod7.const_mul g)
  have hG₀ (z : X) : 0 ≤ G z := by
    dsimp only [G]
    positivity [ha z, hc z]
  have H := derivative_good_bad_bound μ hbad v f score hv hf hs
    (fun z => M * N₁ * a z ^ 10) (fun z => C * N * G z)
    (ha10.const_mul _) (hGi.const_mul _) (mul_nonneg hB hN)
    (fun z => mul_nonneg (mul_nonneg hM hN₁) (pow_nonneg (ha z) _))
    (fun z => mul_nonneg (mul_nonneg hC hN) (hG₀ z))
    hgood herr hscore
  have HG : (∫ z, G z ∂μ) ≤ g * (2 * A) ^ 7 + (K + 1) * 2 ^ 6 * g * A ^ 7 +
      g * ((K + 1) * 2 ^ 7 * g * A ^ 8) := by
    let f₇ := fun z => g * a z ^ 7
    let f₆ := fun z => c z * a z ^ 6
    change (∫ z, (f₇ + f₆) z + g * (c z * a z ^ 7) ∂μ) ≤ _
    rw [integral_add ((ha7.const_mul g).add hprod6) (hprod7.const_mul g)]
    change (∫ z, f₇ z + f₆ z ∂μ) + _ ≤ _
    rw [integral_add (ha7.const_mul g) hprod6]
    rw [integral_const_mul, integral_const_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm7 hg.le) hprod6b)
      (mul_le_mul_of_nonneg_left hprod7b hg.le)
  rw [integral_const_mul, integral_const_mul] at H
  exact H.trans (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hm10 (mul_nonneg hM hN₁))
      (mul_le_mul_of_nonneg_left HG (mul_nonneg hC hN))) le_rfl) le_rfl)

end SigmaModel.SpinContraction
