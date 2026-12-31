module

public import Phi44.Defs.S7.Torus
import Phi44.Proofs.S7.Convex.Laplacian

/-!
# Propagation of the mean form comparison

The two Gaussian form bounds and the additive mean error give the
one-step update of the prefactor in paper lines 4002–4007.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- At the next level the form comparison uses the same Gaussian
Laplacian coefficient and adds the accumulated one-step error. -/
public theorem metric_mean_form_step {B A E : ℝ} (hb : 1 ≤ (b : ℝ)) (hB : 0 ≤ B)
    (hB' : 2 * B ≤ b) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (P : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (P' : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hJ : FormLE (((b : ℝ) ^ 2)⁻¹ • (Jᵀ * J)) (1 + B • (-laplacian N)))
    (hJL : FormLE (Jᵀ * (-laplacian (b * N)) * J) (B • (-laplacian N)))
    (hP : FormLE P (A • (1 + (b : ℝ) • (-laplacian (b * N)))))
    (hP' : FormLE (P' - ((b : ℝ) ^ 2)⁻¹ • (Jᵀ * P * J)) (E • 1)) :
    FormLE P' ((A + E) • (1 + (b : ℝ) • (-laplacian N))) := by
  intro v
  let ℓ := v ⬝ᵥ (-laplacian N *ᵥ v)
  let n := v ⬝ᵥ v
  let w := J *ᵥ v
  have hℓ : 0 ≤ ℓ := by
    change 0 ≤ v ⬝ᵥ (-laplacian N *ᵥ v)
    rw [convex_laplacian_energy]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hcong (M : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) :
      v ⬝ᵥ ((Jᵀ * M * J) *ᵥ v) = w ⬝ᵥ (M *ᵥ w) := by
    simp only [← mulVec_mulVec, w, dotProduct_transpose_mulVec]
    rw [dotProduct_comm]
  have hJJ : v ⬝ᵥ ((Jᵀ * J) *ᵥ v) = w ⬝ᵥ w := by
    simp only [← mulVec_mulVec, w, dotProduct_transpose_mulVec]
  have h₁ := hJ v
  have h₂ := hJL v
  have h₃ := hP w
  have h₄ := hP' v
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
    dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul] at h₁ h₂ h₃ h₄ ⊢
  rw [hJJ] at h₁
  rw [hcong] at h₂ h₄
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans_le hb
  have hb' : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hi : ((b : ℝ) ^ 2)⁻¹ * b = (b : ℝ)⁻¹ := by field_simp
  have hCoeff : B + B / (b : ℝ) ≤ b := by
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left hb' hB, hB']
  have hGaussian :
      ((b : ℝ) ^ 2)⁻¹ * (w ⬝ᵥ w + (b : ℝ) * (w ⬝ᵥ (-laplacian (b * N) *ᵥ w))) ≤
        n + (b : ℝ) * ℓ := by
    change ((b : ℝ) ^ 2)⁻¹ * (w ⬝ᵥ w) ≤ n + B * ℓ at h₁
    change w ⬝ᵥ (-laplacian (b * N) *ᵥ w) ≤ B * ℓ at h₂
    have hh := mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hb₀.le)
    rw [mul_add, ← mul_assoc, hi]
    have hcc := mul_le_mul_of_nonneg_right hCoeff hℓ
    rw [div_eq_mul_inv] at hcc
    linarith only [h₁, hh, hcc]
  have hMean := mul_le_mul_of_nonneg_left h₃ (inv_nonneg.mpr (sq_nonneg (b : ℝ)))
  have hBound := mul_le_mul_of_nonneg_left hGaussian hA
  change v ⬝ᵥ (P' *ᵥ v) - ((b : ℝ) ^ 2)⁻¹ * (w ⬝ᵥ (P *ᵥ w)) ≤ E * n at h₄
  change v ⬝ᵥ (P' *ᵥ v) ≤ (A + E) * (n + (b : ℝ) * ℓ)
  linarith only [hMean, hBound, h₄, mul_nonneg (mul_nonneg hE hb₀.le) hℓ]

end Phi44.Proofs
