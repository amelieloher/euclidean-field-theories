module

public import KPZ.Defs.Plane
import KPZ.Proofs.Foundations.Weight.Lattice

/-!
# Geometry of one lift on the centered cell

Points in a common branch of the lift that approach each other after
division and projection were already close on the original torus.
This is the geometric bound used for the cell masses.
-/

open scoped ENNReal

namespace KPZ

private theorem grid_contract_period {L B d : ℝ} (hL : 0 ≤ L) (hB : 1 ≤ B)
    (hd : |d| ≤ L) (n : ℤ) :
    ∃ k : ℤ, |d - L * (k : ℝ)| ≤ |d - B * L * (n : ℝ)| := by
  obtain ⟨hd₀, hd₁⟩ := abs_le.mp hd
  have hBL : L ≤ B * L := le_mul_of_one_le_left hL hB
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have ht := mul_le_mul_of_nonneg_left hn' (show 0 ≤ B * L by positivity)
    have h₀ : 0 ≤ d + L := by linarith
    have h₁ : 0 ≤ d - B * L * (n : ℝ) := by linarith
    refine ⟨-1, ?_⟩
    rw [Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add, abs_of_nonneg h₀,
      abs_of_nonneg h₁]
    linarith
  · exact ⟨0, by simp only [Int.cast_zero, mul_zero, sub_zero, le_refl]⟩
  · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have ht := mul_le_mul_of_nonneg_left hn' (show 0 ≤ B * L by positivity)
    have h₀ : d - L ≤ 0 := by linarith
    have h₁ : d - B * L * (n : ℝ) ≤ 0 := by linarith
    refine ⟨1, ?_⟩
    rw [Int.cast_one, mul_one, abs_of_nonpos h₀, abs_of_nonpos h₁]
    linarith

public theorem grid_lift_inverse_dist {l : ℝ≥0∞} {B : ℝ} (hB : 1 ≤ B)
    {x y : Plane} (hxy : ∀ i, |x i - y i| ≤ l.toReal) :
    torusNorm l (x - y) ≤ B * torusNorm l (B⁻¹ • (x - y)) := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  rw [mul_comm B, ← div_le_iff₀ hBp]
  apply (Metric.le_infDist ⟨0, WeightAux.zero_mem_lattice l⟩).mpr
  rintro _ ⟨m, rfl⟩
  let d := x - y
  let β : Plane := l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ))
  obtain ⟨k, hk⟩ := Classical.axiomOfChoice fun i =>
    grid_contract_period ENNReal.toReal_nonneg hB (hxy i) (m i)
  let γ : Plane := l.toReal • WithLp.toLp 2 (fun i => (k i : ℝ))
  have hγ : γ ∈ lattice l := ⟨k, rfl⟩
  have hle : ‖d - γ‖ ≤ ‖d - B • β‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    have hi := pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
    rw [sq_abs, sq_abs] at hi
    change (x i - y i - l.toReal * (k i : ℝ)) ^ 2 ≤
      (x i - y i - B * (l.toReal * (m i : ℝ))) ^ 2
    rwa [mul_assoc] at hi
  rw [dist_eq_norm]
  calc
    _ ≤ ‖d - γ‖ / B := by
      apply div_le_div_of_nonneg_right _ hBp.le
      exact (Metric.infDist_le_dist_of_mem hγ).trans_eq (dist_eq_norm d γ)
    _ ≤ ‖d - B • β‖ / B := div_le_div_of_nonneg_right hle hBp.le
    _ = ‖B⁻¹ • (d - B • β)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hBp.le), inv_mul_eq_div]
    _ = ‖B⁻¹ • d - β‖ := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hBp.ne', one_smul]

end KPZ
