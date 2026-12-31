module

public import Phi44.Defs.S8b.Waves
public import Phi44.Defs.S1011.Spectral

/-! The momentum estimate on the wider annuli used for the slice argument
(paper lines 3175–3179). -/

namespace Phi44.Proofs

open Filter MeasureTheory

private theorem annulus_levels {b i : ℕ} (hb : 3 ≤ b) {r : ℝ} (hr : 0 < r)
    (hlo : (b : ℝ)⁻¹ ^ 3 < (b : ℝ) ^ i * r)
    (hhi : i ≠ 0 → (b : ℝ) ^ i * r < (b : ℝ) ^ 2) :
    |(momentumLevel b r : ℝ) - i| ≤ 2 := by
  let j := momentumLevel b r
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hspec := momentumLevel_spec (by omega : 2 ≤ b) hr
  have hj : j ≤ i + 2 := by
    apply hspec.2
    rw [pow_add, mul_right_comm]
    have hh := mul_lt_mul_of_pos_right hlo (pow_pos hb₀ 2)
    have he : (b : ℝ)⁻¹ ^ 3 * (b : ℝ) ^ 2 = (b : ℝ)⁻¹ := by field_simp [hb₀.ne']
    rw [he] at hh
    exact hh.le
  have hi : i ≤ j + 2 := by
    by_contra! hh
    have hexp : j + 3 ≤ i := by omega
    have hmono := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb₁ hexp) hr.le
    have hpow : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ (j + 3) * r := by
      have hh' := mul_le_mul_of_nonneg_right hspec.1 (show 0 ≤ (b : ℝ) ^ 3 by positivity)
      rw [show (b : ℝ)⁻¹ * (b : ℝ) ^ 3 = (b : ℝ) ^ 2 by field_simp [hb₀.ne'],
        mul_right_comm, ← pow_add] at hh'
      exact hh'
    exact (hhi (by omega)).not_ge (hpow.trans hmono)
  change |(j : ℝ) - i| ≤ 2
  apply abs_le.mpr
  have hj' : (j : ℝ) ≤ i + 2 := by exact_mod_cast hj
  have hi' : (i : ℝ) ≤ j + 2 := by exact_mod_cast hi
  constructor <;> linarith only [hj', hi']

/-- Comparison with the stiffness of any annulus containing the momentum.
This is the dispersion-weighted form of the error in paper line 3178. -/
public theorem covariance_position_annulus {b : ℕ} (hb : 3 ≤ b)
    {C K g : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hg' : g ≤ 1)
    {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hflow : ∀ j i : ℕ, u j ≤ (1 + K * g * |(j : ℝ) - i|) * u i ∧
      |(v j)⁻¹ - (v i)⁻¹| ≤ K * (1 + |(j : ℝ) - i|) ^ 2 * u i ^ 2)
    {G : (Fin 4 → ℝ) → ℝ}
    (h : ∀ᵐ p : Fin 4 → ℝ, p ∈ brillouinZone →
      let j := momentumLevel b (euclidNorm p)
      |latticeSymbol p * G p - (v j)⁻¹| ≤ C * u j ^ 2) :
    ∀ᵐ p : Fin 4 → ℝ, p ∈ brillouinZone → ∀ i : ℕ,
      (b : ℝ)⁻¹ ^ 3 < (b : ℝ) ^ i * euclidNorm p →
      (i ≠ 0 → (b : ℝ) ^ i * euclidNorm p < (b : ℝ) ^ 2) →
      |latticeSymbol p * G p - (v i)⁻¹| ≤ (C * (1 + 2 * K) ^ 2 + 9 * K) * u i ^ 2 := by
  filter_upwards [h] with p hp hpzone i hlo hhi
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hR : 0 < (b : ℝ) ^ i * euclidNorm p :=
    (pow_pos (inv_pos.mpr hb₀) 3).trans hlo
  have hr : 0 < euclidNorm p := pos_of_mul_pos_right hR (pow_nonneg hb₀.le _)
  let j := momentumLevel b (euclidNorm p)
  let d := |(j : ℝ) - i|
  have hd : d ≤ 2 := annulus_levels hb hr hlo hhi
  have hd₀ : 0 ≤ d := abs_nonneg _
  have hcoeff : 1 + K * g * d ≤ 1 + 2 * K := by
    have hgd : g * d ≤ 2 := (mul_le_of_le_one_left hd₀ hg').trans hd
    have hh := mul_le_mul_of_nonneg_left hgd hK
    rw [← mul_assoc, mul_comm K 2] at hh
    exact add_le_add_right hh _
  have hcoupl : u j ≤ (1 + 2 * K) * u i :=
    (hflow j i).1.trans (mul_le_mul_of_nonneg_right hcoeff (hu i))
  have hsquare := pow_le_pow_left₀ (hu j) hcoupl 2
  have hstiff := pow_le_pow_left₀ (show 0 ≤ 1 + d by positivity) (show 1 + d ≤ 3 by linarith only [hd]) 2
  calc
    _ ≤ |latticeSymbol p * G p - (v j)⁻¹| + |(v j)⁻¹ - (v i)⁻¹| := abs_sub_le ..
    _ ≤ C * u j ^ 2 + K * (1 + d) ^ 2 * u i ^ 2 := add_le_add (hp hpzone) (hflow j i).2
    _ ≤ C * ((1 + 2 * K) * u i) ^ 2 + K * 3 ^ 2 * u i ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hsquare hC)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstiff hK) (sq_nonneg _))
    _ = _ := by ring

end Phi44.Proofs
