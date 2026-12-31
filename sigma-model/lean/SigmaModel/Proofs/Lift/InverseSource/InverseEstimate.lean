module

public import SigmaModel.Proofs.Lift.InverseSource.AngleBounds
public import SigmaModel.Proofs.Lift.InverseSource.Scales

/-! L4036–L4039. The positive inverse terms and the leading source
remainder have a common fixed-power logarithmic bound. -/

public section

namespace SigmaModel.LiftInverseSource

open LiftFlatScore Finset

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

/-- Estimate the positive terms and the scalar remainder together. The
Gaussian comparison for the polynomial terms is independent of this estimate. -/
theorem inverse_remainder_jet {r d : ℕ} {S : Set E}
    {G : (Joint E I → ℝ) → Joint E I → I → ℝ}
    {score : Joint E I → I → ℝ} {L H ε step Q R₀ : ℝ}
    (h : AngleIterationBounds r d S G score L H ε step R₀) (hstep : 0 ≤ step)
    (hQ : (Fintype.card I : ℝ) * (2 ^ r * H * L) ≤ Q) (hQ₁ : Q ≤ 1)
    {f rem : Joint E I → ℝ} {B V U R : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hf : ∀ p : Joint E I, p.1 ∈ S → JetAt r f p (B * (1 + ‖p.2‖) ^ d))
    (hf' : ∀ p : Joint E I, p.1 ∈ S → ‖p.2‖ ≤ R₀ → JetAt r f p V)
    (hr : ∀ p : Joint E I, p.1 ∈ S → JetAt r rem p (B * (1 + ‖p.2‖) ^ d))
    (hr' : ∀ p : Joint E I, p.1 ∈ S → ‖p.2‖ ≤ R₀ → JetAt r rem p U)
    (J : ℕ) (hR : R + (J + 1) * step ≤ R₀) (p : Joint E I) (hp : p.1 ∈ S)
    (hz : ‖p.2‖ ≤ R) (i : I) :
    let T := fun g p => -(∑ i, score p i * G g p i)
    JetAt r (fun y => G rem y i + ∑ k ∈ Finset.Icc 1 J, G (T^[k] f) y i) p
      (L * (U + B * ε) + J * L * Q * (V + (J + 1) * B * ε)) := by
  intro T
  have hR' : R + step ≤ R₀ := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hstep]
  have hrem := h.local_le rem B U R hB hU (by linarith)
    hr (fun y hy hz => hr' y hy (hz.trans hR')) p hp hz i
  have hsum := positive_inverse_terms h hstep hQ hQ₁ hB hV hf hf' J hR p hp hz i
  exact hrem.add hsum

/-- Absorb the tail and combine logarithmic exponents before the inverse order
is chosen. -/
theorem inverse_budget_absorb (l q v u : ℕ) (J : ℕ)
    {s b L Q V U B ε K : ℝ} (hs : 1 ≤ s) (hb : 1 ≤ b) (hK : 1 ≤ K)
    (_hL : 0 ≤ L) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hL' : L ≤ K * s ^ l) (hQ' : Q ≤ K * b⁻¹ * s ^ q)
    (hV' : V ≤ K * s ^ v) (hU' : U ≤ K * b⁻¹ * s ^ u) (hT : B * ε ≤ K * b⁻¹) :
    L * (U + B * ε) + J * L * Q * (V + (J + 1) * B * ε) ≤
      (2 * K ^ 2 + J * (J + 2) * K ^ 3) * b⁻¹ * s ^ (l + u + q + v) := by
  have hb' : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hU'' : U + B * ε ≤ 2 * K * b⁻¹ * s ^ u := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := u) hs)
      (show 0 ≤ K * b⁻¹ by positivity)
    linarith
  have hV'' : V + (J + 1) * B * ε ≤ (J + 2) * K * s ^ v := by
    have htail : B * ε ≤ K * s ^ v := by
      exact hT.trans ((mul_le_of_le_one_right (by positivity) hb').trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs)))
    calc
      _ ≤ K * s ^ v + (J + 1) * (K * s ^ v) := by
        rw [mul_assoc]
        exact add_le_add hV' (mul_le_mul_of_nonneg_left htail (by positivity))
      _ = _ := by ring
  calc
    _ ≤ K * s ^ l * (2 * K * b⁻¹ * s ^ u) +
        J * (K * s ^ l) * (K * b⁻¹ * s ^ q) * ((J + 2) * K * s ^ v) := by gcongr
    _ = 2 * K ^ 2 * b⁻¹ * s ^ (l + u) +
        J * (J + 2) * K ^ 3 * b⁻¹ * s ^ (l + q + v) := by
      simp only [pow_add]
      ring
    _ ≤ _ := by
      rw [add_mul, add_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) (by positivity)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) (by positivity)

/-- Adding the two Gaussian comparison errors retains a fixed logarithmic exponent. -/
theorem add_comparison_budget {b s V K₁ K₂ : ℝ} (l e : ℕ)
    (hb : 0 ≤ b) (hs : 1 ≤ s) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hV : V ≤ K₁ * b⁻¹ * s ^ l) :
    V + 2 * (K₂ * b⁻¹ * s ^ e) ≤ (K₁ + 2 * K₂) * b⁻¹ * s ^ (l + e) := by
  calc
    _ ≤ K₁ * b⁻¹ * s ^ l + 2 * (K₂ * b⁻¹ * s ^ e) := add_le_add hV le_rfl
    _ ≤ K₁ * b⁻¹ * s ^ (l + e) + (2 * K₂ * b⁻¹) * s ^ (l + e) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) (by positivity)
      · rw [show 2 * (K₂ * b⁻¹ * s ^ e) = (2 * K₂ * b⁻¹) * s ^ e by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) (by positivity)
    _ = _ := by ring

end SigmaModel.LiftInverseSource
