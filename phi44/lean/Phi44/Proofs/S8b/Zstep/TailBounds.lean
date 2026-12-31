module

public import Phi44.Defs.S8b.BareDerivative
import Phi44.Proofs.S8b.Zstep.Remainder

/-! # The uniform derivative remainder and the mass ratio (paper line 2247) -/

namespace Phi44.Proofs

variable {b N P : ℕ} [NeZero b] [NeZero N] [NeZero P] {m : ℕ}

/-- The final scalar estimates apply to every fine-level remainder
certificate. The coefficient (2D) in the remainder bound depends only on
the coefficient (D) of the coarse (g|z^circ|) bound. -/
public theorem zstep_finish_estimates
    {ϱ ν ν' t t' x x' a z Z γ C K' B D c : ℝ} {F : TorusField N → ℝ} {G : TorusField P → ℝ}
    (hx : 0 < x) (_hx' : 0 ≤ x') (hxx' : x' ≤ 2 * x) (ha : 0 ≤ a)
    (hz : 0 < z) (hC : 0 ≤ C) (hK' : 0 ≤ K') (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hc : c ≤ 1 / 2) (hsmall : C * K' * x ^ 2 ≤ 1)
    (hR : DerivRemainderLE b m N ϱ ν t F (K' * x * z))
    (hf : ∀ ε, DerivRemainderLE b m N ϱ ν t F ε →
      |z - zCirc b m N ν t F| ≤ C * x * ε)
    (hg : ∀ ε, DerivRemainderLE b (m + 1) P ϱ ν' t' G ε →
      |Z - zCirc b (m + 1) P ν' t' G| ≤ C * x' * ε)
    (hStep : ∀ ε, DerivRemainderLE b m N ϱ ν t F ε →
      DerivRemainderLE b (m + 1) P ϱ ν' t' G (c * ε + D * x * |zCirc b m N ν t F|) ∧
        |zCirc b (m + 1) P ν' t' G - zCirc b m N ν t F * γ| ≤
          B * ((x ^ 2 + a) * |zCirc b m N ν t F| + x * ε)) :
    |Z / z - γ| ≤ (C * K' * |γ| + C * (K' + 4 * D) + B * (2 + K')) * (x ^ 2 + a) ∧
    ∀ ε, DerivRemainderLE b m N ϱ ν t F ε →
      DerivRemainderLE b (m + 1) P ϱ ν' t' G (ε / 2 + 2 * D * x * z) := by
  let z₀ := zCirc b m N ν t F
  let Z₀ := zCirc b (m + 1) P ν' t' G
  have h₀ : |z - z₀| ≤ C * K' * x ^ 2 * z := (hf _ hR).trans_eq (by ring)
  have hz₀ : |z₀| ≤ 2 * z := by
    have h := (abs_sub z (z - z₀)).trans (add_le_add_right h₀ |z|)
    rw [sub_sub_cancel, abs_of_pos hz] at h
    linarith only [h, mul_le_mul_of_nonneg_right hsmall hz.le]
  have hrec (ε : ℝ) (he : DerivRemainderLE b m N ϱ ν t F ε) :
      DerivRemainderLE b (m + 1) P ϱ ν' t' G (ε / 2 + 2 * D * x * z) :=
    zstep_remainder_recursion hc hD hx.le (zstep_remainder_nonneg he) hz₀ (hStep ε he).1
  refine ⟨?_, hrec⟩
  have h₁ : |Z - Z₀| ≤ (C * (K' + 4 * D)) * x ^ 2 * z := by
    have hh := hg _ (hrec _ hR)
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxx' hC)
      (show 0 ≤ K' * x * z / 2 + 2 * D * x * z by positivity)
    exact (hh.trans hle).trans_eq (by ring)
  have h₂ : |Z₀ - z₀ * γ| ≤ (B * (2 + K')) * (x ^ 2 + a) * z := by
    refine ((hStep _ hR).2).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hz₀ (add_nonneg (sq_nonneg x) ha)
    have h₂ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := x ^ 2) ha)
      (show 0 ≤ K' * z by positivity)
    have h₃ : x * (K' * x * z) ≤ (x ^ 2 + a) * (K' * z) := by
      convert h₂ using 1
      ring
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hB).trans_eq (by ring)
  have hh := zstep_ratio_bound hz ha h₀ h₁ h₂
  rw [abs_of_nonneg (mul_nonneg hC hK'), abs_of_nonneg (by positivity : 0 ≤ C * (K' + 4 * D))] at hh
  exact hh

end Phi44.Proofs
