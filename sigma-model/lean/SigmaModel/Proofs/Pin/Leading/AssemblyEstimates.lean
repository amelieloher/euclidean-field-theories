module

public import SigmaModel.Proofs.Pin.Leading.Approx
public import SigmaModel.Proofs.Pin.Leading.PushEstimate
public import SigmaModel.Proofs.Lift.InverseSource.CommonGaussian

/-! PinTensorLeading, L4474–L4487. Estimates combining the affine remainder
and the covariance perturbation. -/

public section

namespace SigmaModel.PinLeading

open Bg Matrix
open scoped Matrix Matrix.Norms.Elementwise

noncomputable section

theorem spectral_posDef {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ)
    {c C : ℝ} (hc : 0 < c) (h : MatrixInSpectralInterval c C P) : P.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨h.1, fun v hv => ?_⟩
  simp only [star_trivial]
  exact lt_of_lt_of_le (mul_pos hc (Finset.sum_pos' (fun _ _ => sq_nonneg _) (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩))) (h.2 v).1

theorem affine_centered {I : Type} [Fintype I]
    (f : (I → ℝ) → I → ℝ) (M : Matrix I I ℝ) (v : I → ℝ) (z : I → ℝ) (K : ℝ)
    (hz : ‖f z - (v + M *ᵥ z)‖ ≤ K)
    (h0 : ‖f 0 - v‖ ≤ K) (i : I) :
    |f z i - f 0 i - (M *ᵥ z) i| ≤ 2*K := by
  have hz' := (norm_le_pi_norm (f z - (v + M *ᵥ z)) i).trans hz
  have h0' := (norm_le_pi_norm (f 0 - v) i).trans h0
  simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs] at hz' h0'
  rw [show f z i - f 0 i - (M *ᵥ z) i =
    (f z i - (v i + (M *ᵥ z) i)) - (f 0 i - v i) by ring]
  exact (abs_sub _ _).trans (by linarith)

theorem covariance_wedge_error {I : Type} [Fintype I]
    (P Q M : Matrix I I ℝ) (K E : ℝ) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hM : ∀ i j, |M i j| ≤ K) (hPQ : ∀ i j, |P i j - Q i j| ≤ E) (i j : I) :
    |((P * Mᵀ) i j - (M * P) i j) / 2 -
      ((Q * Mᵀ) i j - (M * Q) i j) / 2| ≤ Fintype.card I * K * E := by
  have h₁ : |((P-Q)*Mᵀ) i j| ≤ Fintype.card I * K * E := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k : I, E*K := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, Matrix.sub_apply, Matrix.transpose_apply]
        exact mul_le_mul (hPQ _ _) (hM _ _) (abs_nonneg _) hE
      _ = _ := by simp; ring
  have h₂ : |(M*(P-Q)) i j| ≤ Fintype.card I * K * E := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k : I, K*E := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, Matrix.sub_apply]
        exact mul_le_mul (hM _ _) (hPQ _ _) (abs_nonneg _) hK
      _ = _ := by simp; ring
  rw [show ((P*Mᵀ) i j - (M*P) i j)/2 - ((Q*Mᵀ) i j - (M*Q) i j)/2 =
    (((P-Q)*Mᵀ) i j - (M*(P-Q)) i j)/2 by
      rw [Matrix.sub_mul, Matrix.mul_sub]; simp only [Matrix.sub_apply]; ring]
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  linarith [abs_sub (((P-Q)*Mᵀ) i j) ((M*(P-Q)) i j)]

theorem noise_exp {b : ℝ} (hb : 0 < b) :
    Real.exp (-Real.log b / 2) = spinNoise b := by
  rw [show -Real.log b / 2 = Real.log b * (-(1/2) : ℝ) by ring,
    ← Real.rpow_def_of_pos hb, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow, spinNoise]

end

end SigmaModel.PinLeading
