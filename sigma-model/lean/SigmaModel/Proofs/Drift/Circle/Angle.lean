module

public import SigmaModel.Proofs.Drift.Circle.Gaussian

/-! # Angle moments in the circle calculation, L2571–L2576 -/

public section

namespace SigmaModel.DriftCircleGaussian

open Finset Matrix MvPolynomial
open scoped Matrix

noncomputable section

variable {ι ε : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ε]

/-- The two angle-chart log-density corrections from the cosine expansion. -/
@[expose] def angleFirst (x : ε → Poly ι) : Poly ι := C (1 / 24) * ∑ e, x e ^ 4

/-- The sextic correction to the log density in angle coordinates. -/
@[expose] def angleSecond (x : ε → Poly ι) : Poly ι := C (-1 / 720) * ∑ e, x e ^ 6

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
private theorem direction_pow (d : Derivation ℝ (Poly ι) (Poly ι)) (x : Poly ι) (n : ℕ) :
    d (x ^ n) = (n : Poly ι) * x ^ (n - 1) * d x := by
  rw [d.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]

private theorem linear_moment_step (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (a b : ι → ℝ)
    (m n : ℕ) :
    let E := expect S hS
    let x := linear a
    let y := linear b
    let r := ∑ j, a j * ∑ i, a i * S i j
    let c := ∑ j, b j * ∑ i, a i * S i j
    E (x ^ (m + 1) * y ^ n) =
      (m : ℝ) * r * E (x ^ (m - 1) * y ^ n) +
      (n : ℝ) * c * E (x ^ m * y ^ (n - 1)) := by
  dsimp only
  rw [pow_succ', mul_assoc, expect_linear_mul]
  rw [Derivation.leibniz, direction_pow, direction_pow, direction_linear, direction_linear]
  simp only [smul_eq_mul, map_add]
  rw [add_comm]
  congr 1
  · rw [show linear b ^ n * ((m : Poly ι) * linear a ^ (m - 1) *
        C (∑ j, a j * ∑ i, a i * S i j)) = C ((m : ℝ) * ∑ j, a j * ∑ i, a i * S i j) *
          (linear a ^ (m - 1) * linear b ^ n) by simp only [map_mul, map_natCast]; ring,
      expect_C_mul]
  · rw [show linear a ^ m *
        ((n : Poly ι) * linear b ^ (n - 1) * C (∑ j, b j * ∑ i, a i * S i j)) =
          C ((n : ℝ) * ∑ j, b j * ∑ i, a i * S i j) *
            (linear a ^ m * linear b ^ (n - 1)) by simp only [map_mul, map_natCast]; ring,
      expect_C_mul]

private theorem even_moments (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (a : ι → ℝ) :
    let r := ∑ j, a j * ∑ i, a i * S i j
    expect S hS (linear a ^ 2) = r ∧
    expect S hS (linear a ^ 4) = 3 * r ^ 2 ∧
    expect S hS (linear a ^ 6) = 15 * r ^ 3 := by
  intro r
  have h₂ := linear_moment_step S hS a a 1 0
  have h₄ := linear_moment_step S hS a a 3 0
  have h₆ := linear_moment_step S hS a a 5 0
  dsimp only at h₂ h₄ h₆
  norm_num at h₂ h₄ h₆
  refine ⟨h₂, ?_, ?_⟩
  · dsimp [r]
    rw [h₄, h₂]
    ring
  · dsimp [r]
    rw [h₆, h₄, h₂]
    ring

private theorem mixed_fourth (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (a b : ι → ℝ)
    (r : ℝ) (ha : (∑ j, a j * ∑ i, a i * S i j) = r)
    (hb : (∑ j, b j * ∑ i, b i * S i j) = r) :
    let c := ∑ j, b j * ∑ i, a i * S i j
    expect S hS (linear a ^ 4 * linear b ^ 4) =
      9 * r ^ 4 + 72 * r ^ 2 * c ^ 2 + 24 * c ^ 4 := by
  intro c
  obtain ⟨hb₂, hb₄, _⟩ := even_moments S hS b
  rw [hb] at hb₂ hb₄
  have h₁₁ := linear_moment_step S hS a b 0 1
  have h₁₃ := linear_moment_step S hS a b 0 3
  have h₂₂ := linear_moment_step S hS a b 1 2
  have h₂₄ := linear_moment_step S hS a b 1 4
  have h₃₃ := linear_moment_step S hS a b 2 3
  have h₄₄ := linear_moment_step S hS a b 3 4
  dsimp only at h₁₁ h₁₃ h₂₂ h₂₄ h₃₃ h₄₄
  simp only [ha] at h₁₁ h₁₃ h₂₂ h₂₄ h₃₃ h₄₄
  norm_num at h₁₁ h₁₃ h₂₂ h₂₄ h₃₃ h₄₄
  rw [h₄₄, h₃₃, h₂₄, h₂₂, h₁₃, h₁₁, hb₂, hb₄]
  dsimp [c]
  ring

/-- Evaluate the logarithmic second coefficient for edge increments whose
covariance has a common diagonal. -/
theorem angle_coefficient (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (D : Matrix ε ι ℝ)
    (r : ℝ) (hr : ∀ e, (D * S * Dᵀ) e e = r) :
    let X := fun e => linear (D e)
    let E := expect S hS
    E (angleSecond X) + (E (angleFirst X ^ 2) - (E (angleFirst X)) ^ 2) / 2 =
      -(Fintype.card ε : ℝ) * r ^ 3 / 48 +
        r ^ 2 * (∑ e, ∑ f, (D * S * Dᵀ) e f ^ 2) / 16 +
        (∑ e, ∑ f, (D * S * Dᵀ) e f ^ 4) / 48 := by
  intro X E
  let K := D * S * Dᵀ
  have hK e f : (∑ j, D f j * ∑ i, D e i * S i j) = K e f := by
    simp only [K, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hdiag e : (∑ j, D e j * ∑ i, D e i * S i j) = r := (hK e e).trans (hr e)
  have h4 e : E (X e ^ 4) = 3 * r ^ 2 := by
    simpa only [hdiag] using (even_moments S hS (D e)).2.1
  have h6 e : E (X e ^ 6) = 15 * r ^ 3 := by
    simpa only [hdiag] using (even_moments S hS (D e)).2.2
  have h44 e f : E (X e ^ 4 * X f ^ 4) =
      9 * r ^ 4 + 72 * r ^ 2 * K e f ^ 2 + 24 * K e f ^ 4 := by
    simpa only [hK] using mixed_fourth S hS (D e) (D f) r (hdiag e) (hdiag f)
  have hfirst : E (angleFirst X) = (Fintype.card ε : ℝ) * (3 * r ^ 2) / 24 := by
    simp only [E, angleFirst, expect_C_mul, map_sum, h4, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hsecond : E (angleSecond X) = -(Fintype.card ε : ℝ) * r ^ 3 / 48 := by
    simp only [E, angleSecond, expect_C_mul, map_sum, h6, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hsq : E (angleFirst X ^ 2) =
      (1 / 24 : ℝ) ^ 2 * ∑ e, ∑ f, (9 * r ^ 4 + 72 * r ^ 2 * K e f ^ 2 + 24 * K e f ^ 4) := by
    rw [angleFirst, mul_pow, ← map_pow, pow_two (∑ e, X e ^ 4), Finset.sum_mul]
    simp only [E, expect_C_mul, Finset.mul_sum, map_sum, h44]
  rw [hfirst, hsecond, hsq]
  change _ = -(Fintype.card ε : ℝ) * r ^ 3 / 48 + r ^ 2 * (∑ e, ∑ f, K e f ^ 2) / 16 +
    (∑ e, ∑ f, K e f ^ 4) / 48
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  ring

end

end SigmaModel.DriftCircleGaussian
