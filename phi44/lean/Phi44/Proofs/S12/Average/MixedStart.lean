module

public import Phi44.Proofs.S1314.Cubic.EnergyNorms
public import Phi44.Proofs.S12.Average.SpatialSum
import Phi44.Proofs.S12.Average.Weights
import Mathlib.Tactic.Linarith

/-!
# From a weighted row norm to the mixed norm

Step 7 of Proposition 12.7 (paper line 4290). Summing the scalar
(L^2) norms is controlled by one weighted row (L^2) norm.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

private theorem inv_weight_le {t : ℝ} (ht : 0 ≤ t) :
    (1 + (max (t - 1) 0) ^ 4)⁻¹ ^ 2 ≤ 81 ^ 2 * (1 + t)⁻¹ ^ 8 := by
  let w := (max (t - 1) 0) ^ 4
  have hw : 0 ≤ w := pow_nonneg (le_max_right _ _) _
  have h : (1 + t) ^ 4 ≤ 81 * (1 + w) := by
    by_cases h : t ≤ 2
    · have hp := pow_le_pow_left₀ (add_nonneg zero_le_one ht) (show 1 + t ≤ 3 by linarith) 4
      linarith only [hp, hw]
    · have hp : 1 + t ≤ 3 * max (t - 1) 0 := by
        have h₀ := le_max_left (t - 1) 0
        linarith
      have hh := pow_le_pow_left₀ (add_nonneg zero_le_one ht) hp 4
      rw [mul_pow] at hh
      linarith only [hh, show w = max (t - 1) 0 ^ 4 from rfl]
  have h' : (1 + w)⁻¹ ≤ 81 * ((1 + t) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul] using h
  have hh := pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) h' 2
  rw [mul_pow, ← inv_pow, ← pow_mul, inv_pow] at hh
  rw [← inv_pow] at hh
  exact hh

private theorem cubic_weighted_scalar {I : Type} {μ : Measure (I → ℝ)}
    {F : (I → ℝ) → ℂ} (hF : MemLp F 2 μ) {a : ℝ} (ha : 0 ≤ a) :
    cubicNorm μ (fun φ => (a : ℂ) * F φ) = a * cubicNorm μ F := by
  change cubicNorm μ ((a : ℂ) • F) = _
  rw [cubic_norm_smul hF, Complex.norm_real, Real.norm_of_nonneg ha]

/-- At the matching observation scale, the mixed row norm is bounded
by the unweighted and polynomially weighted row norms. -/
public theorem coarse_mixed_row_bound :
    ∃ B > (0 : ℝ), ∀ (s N : ℕ) [NeZero s] [NeZero N] {I : Type}
      (μ : Measure (I → ℝ)) (x : TorusSite (s * N))
      (M : (I → ℝ) → TorusSite N → ℂ)
      (_hM : ∀ u, MemLp (fun φ => M φ u) 2 μ),
      let W (φ : I → ℝ) (u : TorusSite N) :=
        ((max (torusDist x (scaleSite s u) / s - 1) 0) ^ 4 : ℝ) * M φ u
      (∑ u, cubicNorm μ (fun φ => M φ u)) ≤
        B * (cubicFieldNorm μ M + cubicFieldNorm μ W) := by
  obtain ⟨B, hB, hSum⟩ := coarse_inverse_eighth_sum
  refine ⟨81 * Real.sqrt B, by positivity, ?_⟩
  intro s N _ _ I μ x M hM W
  let d (u : TorusSite N) := torusDist x (scaleSite s u) / s
  let w (u : TorusSite N) := max (d u - 1) 0 ^ 4
  let A (φ : I → ℝ) (u : TorusSite N) := ((1 + w u : ℝ) : ℂ) * M φ u
  have hw u : 0 ≤ w u := pow_nonneg (le_max_right _ _) _
  have hA (u : TorusSite N) : MemLp (fun φ => A φ u) 2 μ := (hM u).const_mul _
  have hW (u : TorusSite N) : MemLp (fun φ => W φ u) 2 μ := (hM u).const_mul _
  have hweights : ∑ u, (1 + w u)⁻¹ ^ 2 ≤ 81 ^ 2 * B := by
    calc
      _ ≤ ∑ u, 81 ^ 2 * (1 + d u)⁻¹ ^ 8 := Finset.sum_le_sum fun u _ =>
        inv_weight_le (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hSum s N x) (by norm_num)
  have hc := mixed_row_sq_le (fun u => 1 + w u) (fun u => cubicNorm μ (fun φ => M φ u))
    (fun u => zero_lt_one.trans_le (le_add_of_nonneg_right (hw u)))
  have he (u : TorusSite N) :
      (1 + w u) * cubicNorm μ (fun φ => M φ u) = cubicNorm μ (fun φ => A φ u) :=
    (cubic_weighted_scalar (hM u) (add_nonneg zero_le_one (hw u))).symm
  simp_rw [he] at hc
  rw [← cubic_fieldNorm_sq_sum hA] at hc
  have h₂ := hc.trans (mul_le_mul_of_nonneg_right hweights (sq_nonneg _))
  have h₃ : (∑ u, cubicNorm μ (fun φ => M φ u)) ≤ 81 * Real.sqrt B * cubicFieldNorm μ A := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (by unfold cubicFieldNorm; positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hB.le]
    exact h₂
  have heq : A = M + W := by
    funext φ u
    change ((1 + w u : ℝ) : ℂ) * M φ u = M φ u + (w u : ℂ) * M φ u
    rw [Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]
  exact h₃.trans (mul_le_mul_of_nonneg_left (by rw [heq]; exact cubic_fieldNorm_add hM hW) (by positivity))

end Phi44.Proofs.Average
