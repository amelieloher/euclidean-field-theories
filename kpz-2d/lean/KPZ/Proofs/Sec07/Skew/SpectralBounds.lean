module

public import KPZ.Proofs.Sec07.Skew.SpectralCoefficient
import KPZ.Proofs.Sec07.Covariance.LowModes
public import KPZ.Proofs.Sec07.Covariance.Lattice
import KPZ.Proofs.Sec07.Covariance.Spectrum
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! A uniform summable majorant for the spatial coefficients and the error
from removing the time multiplier, as in Step 3 of the proof of Lemma 7.4. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap

namespace KPZ.Skew

open Covariance

private theorem abs_contractedPair_le (η : Mollifier) (d : ℝ) (p q : Plane) :
    |contractedPair η d p q| ≤ ‖p‖ * ‖q‖ := by
  have hc (z : Plane) : |cutoffFactor η d z| ≤ 1 := by
    rw [cutoffFactor, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_cosineTransform_le_one η _)
  simp only [contractedPair, abs_mul, abs_neg]
  calc
    _ ≤ |⟪p,q⟫_ℝ| * |cutoffFactor η d p| :=
      mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hc q)
    _ ≤ |⟪p,q⟫_ℝ| := mul_le_of_le_one_right (abs_nonneg _) (hc p)
    _ ≤ _ := abs_real_inner_le_norm p q

private theorem current_abs_bound (η : Mollifier) (ψ : MatrixBump)
    (d : ℝ) (k p q : Plane) (R : ℝ) (hR : 1 ≤ R)
    (hk : ‖k‖ ≤ R) (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) :
    |currentWeight η ψ d k p q| * (1 + totalFrequencySq k p q) ≤
      16 * bumpProduct ψ k p q * R ^ 8 := by
  let M := totalFrequencySq k p q
  have hM : 0 ≤ M := by unfold M totalFrequencySq; positivity
  have hb : 0 ≤ bumpProduct ψ k p q := by unfold bumpProduct; positivity
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hR₂ : 1 ≤ R^2 := one_le_pow₀ hR
  have hk₂ := pow_le_pow_left₀ (norm_nonneg _) hk 2
  have hp₂ := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hq₂ := pow_le_pow_left₀ (norm_nonneg _) hq 2
  have hM₁ : 1 + M ≤ 4 * R^2 := by
    unfold M totalFrequencySq
    linarith only [hk₂, hp₂, hq₂, hR₂]
  let g (p q : Plane) := contractedPair η d p q
  have hG {p q : Plane} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) : |g p q| ≤ R^2 :=
    (abs_contractedPair_le η d p q).trans
      ((mul_le_mul hp hq (norm_nonneg _) hR₀).trans_eq (by ring))
  have hd₁ : |g p q - g q k| ≤ 2 * R^2 := by
    exact (abs_sub _ _).trans ((add_le_add (hG hp hq) (hG hq hk)).trans_eq (by ring))
  have hd₂ : |g p q - g k p| ≤ 2 * R^2 := by
    exact (abs_sub _ _).trans ((add_le_add (hG hp hq) (hG hk hp)).trans_eq (by ring))
  have hs : |‖p‖^2 * (g p q - g q k) + ‖q‖^2 * (g p q - g k p)| ≤ M * (2 * R^2) := by
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul, abs_of_nonneg (sq_nonneg ‖p‖), abs_of_nonneg (sq_nonneg ‖q‖)]
    calc
      _ ≤ ‖p‖^2 * (2 * R^2) + ‖q‖^2 * (2 * R^2) := by gcongr
      _ = (‖p‖^2 + ‖q‖^2) * (2 * R^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by unfold M totalFrequencySq; linarith only [sq_nonneg ‖k‖]) (by positivity)
  have he : |currentWeight η ψ d k p q| ≤ 4 * bumpProduct ψ k p q * R^6 := by
    by_cases hz : M = 0
    · simp only [currentWeight, ← show M = totalFrequencySq k p q from rfl, hz, div_zero,
        mul_zero, zero_mul, abs_zero]
      positivity
    have hh : 0 < M := lt_of_le_of_ne hM (Ne.symm hz)
    change |bumpProduct ψ k p q * (2 * ‖k‖^2 * g p q / M) *
      (‖p‖^2 * (g p q - g q k) + ‖q‖^2 * (g p q - g k p))| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_div, abs_of_nonneg hM,
      abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖k‖), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ bumpProduct ψ k p q * ((2 * R^2 * R^2) / M) * (M * (2 * R^2)) := by
        gcongr
        exact hG hp hq
      _ = _ := by field_simp [hh.ne']; ring
  calc
    _ ≤ (4 * bumpProduct ψ k p q * R^6) * (4 * R^2) :=
      mul_le_mul he hM₁ (by positivity) (by positivity)
    _ = _ := by ring

private theorem cosine_decay (ψ : MatrixBump) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane,
      |cosineTransform ψ.val x| ≤ C * ((1 + ‖x‖) ^ (11 : ℕ))⁻¹ := by
  let f := cosineSchwartz ψ.val
  let c₀ := SchwartzMap.seminorm ℝ 0 0 f
  let c₁ := SchwartzMap.seminorm ℝ 11 0 f
  refine ⟨2 ^ (11 : ℕ) * (c₀ + c₁), by positivity, fun x => ?_⟩
  have h₀ := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 0 x
  have h₁ := SchwartzMap.le_seminorm ℝ 11 0 f x
  have h := pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := 11)
    (norm_nonneg x) (norm_nonneg (iteratedFDeriv ℝ 0 f x)) h₀ (by simpa using h₁)
  simpa only [pow_zero, one_mul, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖),
    Real.rpow_natCast, norm_iteratedFDeriv_zero, f, cosineSchwartz_apply, Real.norm_eq_abs] using h

/-- The factor (1+M) covers both the cyclic average and the time-kernel
error. The bound is uniform in strength cutoff and lattice scale. -/
public theorem weight_planeEnvelope (η : Mollifier) (ψ : MatrixBump) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (p q : Plane), let k := -(p+q)
      |currentWeight η ψ d k p q| * (1 + totalFrequencySq k p q) ≤
        C * (planeEnvelope p * planeEnvelope q) := by
  obtain ⟨C, hC, hdec⟩ := cosine_decay ψ
  refine ⟨16 * C^2, by positivity, ?_⟩
  intro d p q k
  let R := (1 + ‖p‖) * (1 + ‖q‖)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (norm_nonneg p)) (le_add_of_nonneg_right (norm_nonneg q))
  have hsum : ‖p‖ + ‖q‖ ≤ R := by
    unfold R
    nlinarith only [mul_nonneg (norm_nonneg p) (norm_nonneg q)]
  have hp : ‖p‖ ≤ R := (le_add_of_nonneg_right (norm_nonneg q)).trans hsum
  have hq : ‖q‖ ≤ R := (le_add_of_nonneg_left (norm_nonneg p)).trans hsum
  have hk : ‖k‖ ≤ R := (by simpa only [k, norm_neg] using norm_add_le p q :
    ‖k‖ ≤ ‖p‖ + ‖q‖).trans hsum
  refine (current_abs_bound η ψ d k p q R hR hk hp hq).trans ?_
  have hb : bumpProduct ψ k p q ≤
      (C * ((1 + ‖p‖) ^ (11 : ℕ))⁻¹) * (C * ((1 + ‖q‖) ^ (11 : ℕ))⁻¹) := by
    have hc (z : Plane) : cosineTransform ψ.val z ^ 2 ≤ |cosineTransform ψ.val z| := by
      have hh := abs_cosineTransform_le_one ψ.val z
      rw [← sq_abs]
      rw [pow_two]
      exact mul_le_of_le_one_right (abs_nonneg _) hh
    have hk' : cosineTransform ψ.val k ^ 2 ≤ 1 := (hc k).trans (abs_cosineTransform_le_one _ _)
    unfold bumpProduct
    rw [mul_pow, mul_pow]
    calc
      _ ≤ 1 * (C * ((1 + ‖p‖) ^ (11 : ℕ))⁻¹) * (C * ((1 + ‖q‖) ^ (11 : ℕ))⁻¹) := by
        gcongr
        · exact (hc p).trans (hdec p)
        · exact (hc q).trans (hdec q)
      _ = _ := by rw [one_mul]
  calc
    _ ≤ 16 * ((C * ((1 + ‖p‖) ^ (11 : ℕ))⁻¹) * (C * ((1 + ‖q‖) ^ (11 : ℕ))⁻¹)) * R^8 := by
      gcongr
    _ = _ := by
      unfold R planeEnvelope
      field_simp

end KPZ.Skew
