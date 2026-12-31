module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Defs

/-!
# Homogeneous harmonic normalization (P2:L5139–5142)

The normalized projection pairs with traceless coefficients, with a reciprocal
normalization at most one.
-/

public section

namespace SigmaModel.HarmonicTrace

open Bg Finset
open scoped InnerProductSpace

/-- The full ordered-index tensor norm of a power is the corresponding power
of the ambient Euclidean norm, also in degree zero. -/
theorem norm_spinPower {n r : ℕ} (z : Amb n) :
    ‖spinPower r z‖ = ‖z‖ ^ r := by
  have hs : ‖spinPower r z‖ ^ 2 = (‖z‖ ^ 2) ^ r := by
    rw [EuclideanSpace.norm_sq_eq (spinPower r z), EuclideanSpace.norm_sq_eq z]
    simp only [spinPower]
    simp_rw [Real.norm_eq_abs, sq_abs, pow_two, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin r) (j : Fin n) => z j * z j)]
    simp
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hs
  nlinarith [norm_nonneg (spinPower r z), pow_nonneg (norm_nonneg z) r]

/-- The reciprocal normalization of a unit-norm harmonic is at most one. -/
theorem inv_normalization_le_one {n l : ℕ} (hn : 0 < n)
    {P : SpinTensor n l →L[ℝ] SpinTensor n l} {c : ℝ} (h : IsSpinHarmonic P c) :
    c⁻¹ ≤ 1 := by
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1, by simp⟩
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hp := (symTraceless n l).norm_starProjection_apply_le (spinPower l (e : Amb n))
  rw [← (HarmonicDefs.proof n l P c h).1, norm_spinPower, he, one_pow] at hp
  have hnorm := h.2.2 e
  rw [spinHarmonic, norm_smul, Real.norm_of_nonneg h.1.le] at hnorm
  have hi := congrArg (fun t : ℝ => c⁻¹ * t) hnorm
  simp only [← mul_assoc, inv_mul_cancel₀ h.1.ne', one_mul, mul_one] at hi
  rwa [← hi]

/-- Traceless coefficients evaluate the homogeneous harmonic after reciprocal scaling. -/
theorem normalized_pairing {n l : ℕ}
    {P : SpinTensor n l →L[ℝ] SpinTensor n l} {c : ℝ} (h : IsSpinHarmonic P c)
    {H : SpinTensor n l} (hH : IsSymmetricTraceless H) (z : Amb n) :
    inner ℝ (c⁻¹ • H) (spinHarmonic P c z) = inner ℝ H (spinPower l z) := by
  have he := (h.2.1 (spinPower l z)).2 H hH
  rw [inner_sub_left, sub_eq_zero] at he
  rw [spinHarmonic, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, inv_mul_cancel₀ h.1.ne', one_mul, real_inner_comm (P (spinPower l z)) H, ← he,
    real_inner_comm H (spinPower l z)]

end SigmaModel.HarmonicTrace
