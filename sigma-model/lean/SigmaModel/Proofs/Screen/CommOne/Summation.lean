module

public import SigmaModel.Proofs.Screen.SeparatedDual.LogTelescope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Scalar sums for L6046–L6049
The square of the inverse-norm bound is summed with weights L^{-d}.
-/

public section

namespace SigmaModel.ScreenCommOne

theorem geometric_weights_le {L : ℕ} (hL : 2 ≤ L) (J : ℕ) :
    (∑ d ∈ Finset.range (J+1), ((L : ℝ) ^ d)⁻¹) ≤ 2 := by
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hterm (d : ℕ) : ((L : ℝ) ^ d)⁻¹ ≤ (1/2 : ℝ) ^ d := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hLr) _
  refine (Finset.sum_le_sum (fun d _ => hterm d)).trans ?_
  have hs := summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have h := hs.sum_le_tsum (Finset.range (J+1)) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  norm_num at h
  exact h

/-- The logarithmic weight telescope specialised to the entry level. -/
theorem log_weights_le {L : ℕ} (hL : 2 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ,
      (∑ d ∈ Finset.range (J+1),
        ((L : ℝ) ^ d)⁻¹ * screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J-d)) ^ 2) ≤ C := by
  obtain ⟨C, hC, hb⟩ := ScreenLogTelescope.proof L hL
  refine ⟨C, hC, fun J => ?_⟩
  have h := hb J J
  have he : screenLog (L ^ J : ℕ) ((L : ℝ) ^ J) = 1 := by
    rw [screenLog, Nat.cast_pow, div_self (by positivity), Real.log_one, max_self, add_zero]
  simpa only [min_self, he, one_pow, mul_one] using h

/-- A weighted sum over planes and scales preserves a bound with two inverse powers of L^d. -/
theorem sum_product_bounds {ι : Type*} (P : Finset ι) {L J : ℕ} (hL : 2 ≤ L)
    (c : ι → ℝ) (a : ι × ℕ → ℝ) (N C D : ℝ)
    (hN : 0 ≤ N) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : ∀ z ∈ P, 0 ≤ c z ∧ c z ≤ C)
    (ha : ∀ z ∈ P, ∀ d ≤ J, a (z,d) ≤
      N * screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J-d)) ^ 2 / ((L : ℝ) ^ d) ^ 2)
    (hlog : (∑ d ∈ Finset.range (J+1),
      ((L : ℝ) ^ d)⁻¹ * screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J-d)) ^ 2) ≤ D) :
    (∑ z ∈ P ×ˢ Finset.range (J+1), ((L : ℝ) ^ z.2)⁻¹) *
      (∑ z ∈ P ×ˢ Finset.range (J+1), (c z.1 / ((L : ℝ) ^ z.2)⁻¹) * a z) ≤
      2 * (P.card : ℝ) ^ 2 * C * N * D := by
  let S := Finset.range (J+1)
  let w (d : ℕ) := ((L : ℝ) ^ d)⁻¹
  let b (d : ℕ) := screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J-d))
  have hw (d : ℕ) : 0 < w d := by dsimp [w]; positivity
  have hfirst : (∑ z ∈ P ×ˢ S, w z.2) ≤ P.card * 2 := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (geometric_weights_le hL J) (by positivity)
  have hsecond : (∑ z ∈ P ×ˢ S, c z.1 / w z.2 * a z) ≤ P.card * (C * N * D) := by
    rw [Finset.sum_product]
    calc
      _ ≤ ∑ z ∈ P, ∑ d ∈ S, C * N * (w d * b d ^ 2) := by
        refine Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun d hd => ?_
        have hdJ : d ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
        calc
          _ ≤ c z / w d * (N * b d ^ 2 / ((L : ℝ) ^ d) ^ 2) :=
            mul_le_mul_of_nonneg_left (ha z hz d hdJ)
              (div_nonneg (hc z hz).1 (hw d).le)
          _ ≤ C / w d * (N * b d ^ 2 / ((L : ℝ) ^ d) ^ 2) := by
            gcongr
            exact (hc z hz).2
          _ = _ := by
            dsimp [w]
            field_simp
      _ = P.card * (C * N * ∑ d ∈ S, w d * b d ^ 2) := by
        simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by gcongr
  change (∑ z ∈ P ×ˢ S, w z.2) *
    (∑ z ∈ P ×ˢ S, (c z.1 / w z.2) * a z) ≤ _
  have hnon : 0 ≤ ∑ z ∈ P ×ˢ S, w z.2 := Finset.sum_nonneg fun z _ => (hw z.2).le
  calc
    _ ≤ (∑ z ∈ P ×ˢ S, w z.2) * (P.card * (C * N * D)) :=
      mul_le_mul_of_nonneg_left hsecond hnon
    _ ≤ (P.card * 2) * (P.card * (C * N * D)) :=
      mul_le_mul_of_nonneg_right hfirst (by positivity)
    _ = _ := by ring

end SigmaModel.ScreenCommOne
