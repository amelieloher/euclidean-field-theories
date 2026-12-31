module

public import SigmaModel.Proofs.FieldLimit.Scale.Scale
public import SigmaModel.Proofs.Point.Return.Scales
public import SigmaModel.Statements.Loc.Chain

/-! Cell-scale arithmetic for L7883–L7888, L8055–L8056 and L8081. -/

public section

namespace SigmaModel.FieldDyadicDrift

theorem scale_factor {β r m B : ℝ} {L k : ℕ} (hβ : 0 < β) (hr : 0 < r)
    (hL : 0 < L) (hB : 0 < B) (hm : m = r / (L : ℝ)^k) :
    Real.sqrt (pointTime β r) * (m / ((L : ℝ)^k * Real.sqrt (B / β))) =
      m^2 / Real.sqrt B := by
  unfold pointTime
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr.le, Real.sqrt_div hB.le, hm]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hβ), ne_of_gt (Real.sqrt_pos.mpr hB),
    ne_of_gt (show (0 : ℝ) < L by exact_mod_cast hL)]

theorem discrete_scale {m B L : ℝ} (hm : 1 ≤ m) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hs : m ≤ L * B ^ (1 / 6 : ℝ)) :
    m^2 / Real.sqrt B ≤ L^3 / m ∧ (Real.sqrt B)⁻¹ ≤ L / m ∧
      m^2 ≤ L^2 * B := by
  have hm' : 0 < m := by linarith
  have hB' : 0 < B := by linarith
  have hsqrt := Real.sqrt_pos.mpr hB'
  have hcube : m^3 ≤ L^3 * Real.sqrt B := by
    have h := pow_le_pow_left₀ hm'.le hs 3
    rw [mul_pow, ← Real.rpow_mul_natCast hB'.le, show (1 / 6 : ℝ) * (↑(3 : ℕ)) = 1/2 by norm_num,
      ← Real.sqrt_eq_rpow] at h
    exact h
  constructor
  · apply (le_div_iff₀ hm').mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hsqrt).mpr
    calc
      _ = m^3 := by ring
      _ ≤ _ := hcube
  · constructor
    · have h₁ : B ^ (1/6 : ℝ) ≤ B ^ (1/2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
      rw [← Real.sqrt_eq_rpow] at h₁
      rw [inv_eq_one_div, div_le_div_iff₀ hsqrt hm']
      simpa using hs.trans (mul_le_mul_of_nonneg_left h₁ (by linarith))
    · have h₁ : B ^ (1/6 : ℝ) ≤ B ^ (1/2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
      rw [← Real.sqrt_eq_rpow] at h₁
      have h := pow_le_pow_left₀ hm'.le (hs.trans
        (mul_le_mul_of_nonneg_left h₁ (by linarith))) 2
      rwa [mul_pow, Real.sq_sqrt hB'.le] at h

theorem collar_mono {R s u v : ℕ} (a : Site R R) (h : u ≤ v) :
    square (a + ((v : ZMod R), (v : ZMod R))) (s - 2 * v) ⊆
      square (a + ((u : ZMod R), (u : ZMod R))) (s - 2 * u) := by
  intro x hx
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx ⊢
  obtain ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ := hx
  simp only at hi hj
  refine ⟨(v - u + i, v - u + j), ⟨by simp only; omega, by simp only; omega⟩, ?_⟩
  have e : ((v : ℕ) : ZMod R) = (u : ZMod R) + ((v - u : ℕ) : ZMod R) := by
    rw [← Nat.cast_add]; congr 1; omega
  ext
  · simp only [Prod.fst_add, Nat.cast_add, e]; ring
  · simp only [Prod.snd_add, Nat.cast_add, e]; ring

end SigmaModel.FieldDyadicDrift
