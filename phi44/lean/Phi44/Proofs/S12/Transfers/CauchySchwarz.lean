module

public import Phi44.Defs.S12.Setup
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Cauchy–Schwarz for the complex gradient transfer

Finite-dimensional and conditional integral forms used in
Proposition 12.3, paper lines 4064–4074.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.Transfers

/-- The squared Euclidean norm of a complex array with one row. -/
@[expose] public noncomputable def vectorSq {I : Type*} [Fintype I] (v : I → ℂ) : ℝ≥0∞ :=
  ∑ i, ‖v i‖ₑ ^ 2

/-- The pairing is linear in its second argument. -/
@[expose] public noncomputable def pairing {I : Type*} [Fintype I] (v w : I → ℂ) : ℂ :=
  ∑ i, conj (v i) * w i

public theorem pairing_sq_le {I : Type*} [Fintype I] (v w : I → ℂ) :
    ‖pairing v w‖ₑ ^ 2 ≤ vectorSq v * vectorSq w := by
  have hn : ‖pairing v w‖ ≤ ∑ i, ‖v i‖ * ‖w i‖ := by
    simpa only [pairing, norm_mul, Complex.norm_conj] using
      (norm_sum_le Finset.univ (fun i => conj (v i) * w i))
  have hs : ‖pairing v w‖ ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) * (∑ i, ‖w i‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖))
  have hnorm (a : I → ℂ) : vectorSq a = ENNReal.ofReal (∑ i, ‖a i‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg ‖a i‖]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hnorm v, hnorm w, ← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => sq_nonneg ‖v i‖),
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hs

/-- Pointwise Cauchy–Schwarz followed by Cauchy–Schwarz in the conditional
law, with the result expressed in squared norms. -/
public theorem integral_sq_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u : X → ℂ) (hi : Integrable u μ) {a b : X → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    (h : ∀ᵐ x ∂μ, ‖u x‖ₑ ^ 2 ≤ a x * b x) :
    ‖∫ x, u x ∂μ‖ₑ ^ 2 ≤ (∫⁻ x, a x ∂μ) * ∫⁻ x, b x ∂μ := by
  let half : ℝ := 1 / 2
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hroot (r : ℝ≥0∞) : (r ^ (2 : ℕ)) ^ half = r := by
    rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num [half]
  have hsquare (r : ℝ≥0∞) : (r ^ half) ^ (2 : ℕ) = r := by
    rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num [half]
  have hmul (r s : ℝ≥0∞) : (r * s) ^ half = r ^ half * s ^ half :=
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num [half])
  have hu : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ a x ^ half * b x ^ half := by
    filter_upwards [h] with x hx
    rw [← hmul, ← hroot ‖u x‖ₑ]
    exact ENNReal.rpow_le_rpow hx (by norm_num [half])
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hh
    (ha.pow_const half) (hb.pow_const half)
  simp only [Pi.mul_apply, ENNReal.rpow_ofNat, hsquare] at hholder
  have hnorm : ‖∫ x, u x ∂μ‖ₑ ≤ ((∫⁻ x, a x ∂μ) * ∫⁻ x, b x ∂μ) ^ half := by
    rw [hmul]
    have hle : ‖∫ x, u x ∂μ‖ₑ ≤ ∫⁻ x, ‖u x‖ₑ ∂μ := by
      simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    exact hle.trans ((lintegral_mono_ae hu).trans hholder)
  exact (pow_le_pow_left' hnorm 2).trans_eq (hsquare _)

/-- Pairing with a real matrix commutes with moving its transpose to the other
argument, also for complex test vectors. -/
public theorem pairing_transpose {I K : Type*} [Fintype I] [Fintype K]
    (A : Matrix I K ℝ) (v : K → ℂ) (w : I → ℂ) :
    pairing v (fun k => ∑ i, (A i k : ℂ) * w i) =
      pairing (fun i => ∑ k, (A i k : ℂ) * v k) w := by
  simp only [pairing, Finset.mul_sum, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The complex squared norm is the sum of the two squared real norms. -/
public theorem vectorSq_split {I : Type*} [Fintype I] (v : I → ℂ) :
    vectorSq v = (∑ i, ‖(v i).re‖ₑ ^ 2) + ∑ i, ‖(v i).im‖ₑ ^ 2 := by
  rw [vectorSq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg (v i)), ← ENNReal.ofReal_pow (norm_nonneg (v i).re),
    ← ENNReal.ofReal_pow (norm_nonneg (v i).im),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  ring_nf

end Phi44.Proofs.Transfers
