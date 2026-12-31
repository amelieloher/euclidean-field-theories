module

public import Phi44.Proofs.P1.Couple.PrecisionSymbol
import Phi44.Proofs.Foundations.Fnd.Ineq.Blocks
import Phi44.Proofs.S7.Coercive.Forms

/-! Block and terminal precision lower bounds giving the covariance estimates
at paper line 3320. The block Poincaré inequality gives a lower bound at fixed
block size directly from the reference form. -/

namespace Phi44.Proofs

open Matrix

private theorem ref_form_lower {N : ℕ} [NeZero N] (R : Matrix (TorusSite N) (TorusSite N) ℝ)
    {c t : ℝ}
    (hR : FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ))) R)
    (v : TorusField N) :
    c * (v ⬝ᵥ (-laplacian N *ᵥ v)) + c * t * (v ⬝ᵥ v) ≤ v ⬝ᵥ (R *ᵥ v) := by
  have hh := hR v
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    dotProduct_add, smul_eq_mul, mul_add] at hh
  simpa only [mul_assoc] using hh

/-- Adding the block observation to the reference precision gives a positive
lower bound depending on the fixed block size. -/
public theorem coupling_reference_block_precision {b N : ℕ} [NeZero b] [NeZero N]
    (ho : Odd b) (R : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hR : FormLE (c • (-laplacian (b * N) + t • (1 : Matrix _ _ ℝ))) R) :
    let k := min c (1 / 2)
    FormLE ((k * ((b : ℝ) ^ 2)⁻¹) • (1 : Matrix (TorusSite (b * N)) _ ℝ))
      (R + (blockAvg b N)ᵀ * blockAvg b N) := by
  intro k v
  let T := blockAvg b N
  let q := v ⬝ᵥ (-laplacian (b * N) *ᵥ v)
  let s := ∑ x, (T *ᵥ v) x ^ 2
  have hq : 0 ≤ q := coercive_laplacian_nonneg v
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hP := blockPoincare b N ho v
  have hk : 0 ≤ k := le_min hc.le (by norm_num)
  have hk₁ : k ≤ c := min_le_left _ _
  have hk₂ : 2 * k ≤ 1 := by linarith only [min_le_right c (1 / 2 : ℝ)]
  have href := ref_form_lower R hR v
  have hR' : c * q ≤ v ⬝ᵥ (R *ᵥ v) :=
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc.le ht) hv)).trans href
  have hT : v ⬝ᵥ ((Tᵀ * T) *ᵥ v) = s := by
    rw [← Matrix.mulVec_mulVec, ← dotProduct_transpose_mulVec, Matrix.transpose_transpose]
    simp only [s, dotProduct, pow_two]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.add_mulVec, dotProduct_add]
  change (k * ((b : ℝ) ^ 2)⁻¹) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (R *ᵥ v) + v ⬝ᵥ ((Tᵀ * T) *ᵥ v)
  rw [hT, mul_assoc]
  calc
    _ ≤ k * (q + 2 * s) := by
      apply mul_le_mul_of_nonneg_left _ hk
      simpa only [q, s, T, dotProduct, pow_two] using hP
    _ ≤ c * q + s := by
      nlinarith only [mul_le_mul_of_nonneg_right hk₁ hq, mul_le_mul_of_nonneg_right hk₂ hs]
    _ ≤ _ := add_le_add hR' le_rfl

/-- At the terminal level the last mass supplies the positive precision gap
without a block observation. -/
public theorem coupling_reference_terminal_precision {N : ℕ} [NeZero N]
    (R : Matrix (TorusSite N) (TorusSite N) ℝ) {c t : ℝ} (hc : 0 < c)
    (hR : FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ))) R) :
    FormLE ((c * t) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) R := by
  intro v
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact (le_add_of_nonneg_left (mul_nonneg hc.le (coercive_laplacian_nonneg v))).trans
    (ref_form_lower R hR v)

end Phi44.Proofs
