module

public import Phi44.Proofs.S12.Transfers.PathPairing
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Real energies of complex test vectors

The real and imaginary parts are used separately in (e.metric).
Their energies combine by Cauchy–Schwarz as in paper lines 4062–4068.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.Transfers

/-- The real sum of squares of a complex vector. -/
@[expose] public noncomputable def energy {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

public theorem energy_nonneg {I : Type*} [Fintype I] (v : I → ℂ) : 0 ≤ energy v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

public theorem vectorSq_energy {I : Type*} [Fintype I] (v : I → ℂ) :
    vectorSq v = ENNReal.ofReal (energy v) := by
  rw [energy, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

public theorem energy_split {I : Type*} [Fintype I] (v : I → ℂ) :
    energy v = (∑ i, (v i).re ^ 2) + ∑ i, (v i).im ^ 2 := by
  simp only [energy, Complex.sq_norm, Complex.normSq_apply, ← pow_two, Finset.sum_add_distrib]

public theorem energy_sub {I : Type*} [Fintype I] (a b : I → ℂ) :
    energy (a - b) = energy a + energy b - 2 * (pairing a b).re := by
  simp only [energy, pairing, Pi.sub_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The Hessian energy is the sum of the energies of the real vectors. -/
@[expose] public noncomputable def quadratic {I : Type*} [Fintype I]
    (H : Matrix I I ℝ) (v : I → ℂ) : ℝ :=
  (pairing v (act H v)).re

public theorem quadratic_split {I : Type*} [Fintype I] (H : Matrix I I ℝ) (v : I → ℂ) :
    quadratic H v =
      (fun i => (v i).re) ⬝ᵥ (H *ᵥ fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ (H *ᵥ fun i => (v i).im) := by
  simp only [quadratic, pairing, act, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, Complex.im_sum, Complex.mul_im, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]

public theorem measurable_energy {X I : Type*} [MeasurableSpace X] [Fintype I]
    {v : X → I → ℂ} (hv : ∀ i, Measurable (fun x => v x i)) :
    Measurable (fun x => energy (v x)) :=
  Finset.measurable_sum _ fun i _ => (hv i).norm.pow_const _

/-- A square-integrable array has integrable real energy. -/
public theorem integrable_energy {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} {v : X → I → ℂ} (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    Integrable (fun x => energy (v x)) μ :=
  integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq_norm (hv i).aestronglyMeasurable).mp (hv i)

public theorem integral_energy_eq {I X : Type*} [Fintype I] [MeasurableSpace X]
    {μ : Measure X} {v : X → I → ℂ} (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    ENNReal.ofReal (∫ x, energy (v x) ∂μ) = ∫⁻ x, vectorSq (v x) ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_energy hv) (ae_of_all _ fun _ => energy_nonneg _)]
  exact lintegral_congr fun _ => (vectorSq_energy _).symm

public theorem sqNormField_energy {N I : Type*} [Fintype I] [Fintype N]
    {μ : Measure (N → ℝ)} {v : (N → ℝ) → I → ℂ} (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    (sqNormField μ v).toReal = ∫ x, energy (v x) ∂μ := by
  have he : sqNormField μ v = ∫⁻ x, vectorSq (v x) ∂μ := rfl
  rw [he, ← integral_energy_eq hv, ENNReal.toReal_ofReal (integral_nonneg fun _ => energy_nonneg _)]

end Phi44.Proofs.Transfers
